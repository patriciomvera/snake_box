import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s40132 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8121131065) (lf 9076689878363098628116) (lf 57349)) (node (lf 3154485291) (lf 864776894858919964) (lf 3154485291) (lf 3154485291)) (node (lf 116561924391044) (lf 9150449837458353291292) (lf 116561924391044) (lf 116561924391044)) (node (lf 6510338127) (lf 1107976778201088038) (lf 6510338127) (lf 6510338127))) (node (node (lf 1006739467) (lf 3514795) (lf 6789149506826970382372) (lf 1006739467)) (node (lf 62126769446957) (lf 918834384642531382) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939109294114947084) (lf 9298077842039919706156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927719) (lf 9076437670186895654920) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339626117) (lf 3391803) (lf 8560226095687728234544) (lf 99516339626117)) (node (lf 65424767508503) (lf 94568469331996) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308436063486623764) (lf 8855401031261475225664) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 130307497500845) (lf 7969633027961332547596) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 15033958556) (lf 3285391) (lf 9076897092324469669996) (lf 15033958556)) (node (lf 1548443) (lf 109963377180726) (lf 1548443) (lf 1548443)) (node (lf 6510288981) (lf 1107970729880502284) (lf 6510288981) (lf 6510288981)) (node (lf 2007157) (lf 9076473702282449567758) (lf 2007157) (lf 2007157)))) (node (node (node (lf 729663413244969092) (lf 136905641107641) (lf 6493992586751244533782) (lf 729663413244969092)) (node (lf 90673421238059478307651620) (lf 98960543219742) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 126457260597382) (lf 918834384642424862) (lf 126457260597382) (lf 126457260597382)) (node (lf 123709890961617) (lf 1062950677531951160) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9887797121271134789636) (lf 3375385) (lf 7969822192339821985828) (lf 9887797121271134789636)) (node (lf 1466419) (lf 1008911876090257472) (lf 1466419) (lf 1466419)) (node (lf 61028331806791) (lf 8855301942174068244526) (lf 61028331806791) (lf 61028331806791)) (node (lf 108807751488355205487820872) (lf 8707538817509052563464) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 47832447049751) (lf 3375437) (lf 8707800052675719594040) (lf 47832447049751)) (node (lf 135801968418983) (lf 12214255646) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443416725) (lf 9298276015816687157320) (lf 16443416725) (lf 16443416725)) (node (lf 132507192058031) (lf 7305649320498383061004) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 88255274414894044026257412) (lf 3506557) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094009373) (lf 136352327729216) (lf 4094009373) (lf 4094009373)) (node (lf 136904298930377) (lf 1107970730014720014) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104933028053) (lf 9002803819577788989454) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1220741) (lf 139104597409980) (lf 8781442895090918227990) (lf 1220741)) (node (lf 26941189349391) (lf 94568939372588) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027399367) (lf 112155421147166) (lf 14027399367) (lf 14027399367)) (node (lf 1876131) (lf 1098992668690514000) (lf 1876131) (lf 1876131))) (node (node (lf 43433863536651) (lf 3195173) (lf 9076734923155465437220) (lf 43433863536651)) (node (lf 29140480991253) (lf 112155421147203) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412361) (lf 9150449850652492824628) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712016073) (lf 9002803816279254106120) (lf 16712016073) (lf 16712016073))) (node (node (lf 5973155849) (lf 3539285) (lf 8707836089169320017990) (lf 5973155849)) (node (lf 4362543159) (lf 112161729380396) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748167) (lf 96767426125872) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584194641) (lf 9002803818478277361676) (lf 7584194641) (lf 7584194641))) (node (node (lf 12282290311) (lf 12215148598) (lf 12282290311) (lf 12282290311)) (node (lf 4362592303) (lf 138552156323916) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 891797948437413910) (lf 1810635) (lf 1810635)) (node (lf 66528440148023) (lf 6493929535256949604372) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 13355786375) (lf 8389402689) (lf 7969930271034297679894) (lf 13355786375)) (node (lf 131403519221903) (lf 1080959575597277230) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668971721) (lf 7379508371979579588652) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443580645) (lf 1108016360619688046) (lf 16443580645) (lf 16443580645))) (node (node (lf 10134659219) (lf 3178801) (lf 9076770953051996094502) (lf 10134659219)) (node (lf 134702591025317) (lf 1135023662652096579) (lf 134702591025317) (lf 134702591025317)) (node (lf 131956429430984) (lf 1116992771199713334) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722466349) (lf 8707800026287440527368) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10537312397) (lf 3408225) (lf 9003074071839315427408) (lf 10537312397)) (node (lf 16711622837) (lf 123156980039726) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571270) (lf 1098963530357309448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132506789224625) (lf 5534689832924518449166) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879620745) (lf 15033720928) (lf 11879620745) (lf 11879620745)) (node (lf 12953559225) (lf 131956428636256) (lf 12953559225) (lf 12953559225)) (node (lf 6241820701) (lf 936838890701586468) (lf 6241820701) (lf 6241820701)) (node (lf 16577880247) (lf 9002758786880050085908) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 90119) (lf 8121032761) (lf 9002947938064399990804) (lf 90119)) (node (lf 11745452171) (lf 89620667285532) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 9298113862040845713436) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 972874286937866288) (lf 6375989279) (lf 6375989279))) (node (node (lf 13624254603) (lf 3211529) (lf 8560036937906308562980) (lf 13624254603)) (node (lf 1369155863667154988) (lf 963870381587324982) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 13758980237) (lf 9150539918246993887276) (lf 13758980237) (lf 13758980237)) (node (lf 16040927463) (lf 7305577260705321746440) (lf 16040927463) (lf 16040927463))) (node (node (lf 954862087519248530) (lf 3350935) (lf 8560262124484747264048) (lf 954862087519248530)) (node (lf 93694038668630720082395158) (lf 105563585773596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771155) (lf 9150666030031676768320) (lf 134704738771155) (lf 134704738771155)) (node (lf 8855504637150434525356) (lf 6051198665889813790732) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 319523) (lf 3342709) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 117659958689846) (lf 1466539) (lf 1466539)) (node (lf 8120967257) (lf 738675560569667598) (lf 8120967257) (lf 8120967257)) (node (lf 68727329300533) (lf 7305649321597894688782) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 2483101701) (lf 1121531563521802424) (lf 7969732112650693017622) (lf 2483101701)) (node (lf 130303739125901) (lf 109955995164702) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933703852103) (lf 1116992771199516702) (lf 48933703852103) (lf 48933703852103)) (node (lf 1013431976714764496) (lf 936857584546742342) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95118293049477) (lf 3391773) (lf 9076626836764408348708) (lf 95118293049477)) (node (lf 3691405331) (lf 1116998268757762112) (lf 3691405331) (lf 3691405331)) (node (lf 52232104501263) (lf 8855337970971087274030) (lf 52232104501263) (lf 52232104501263)) (node (lf 13282196226605860044872) (lf 8707601867903835865096) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 963870385950048390) (lf 3539277) (lf 8707836081472738623544) (lf 963870385950048390)) (node (lf 135802505322647) (lf 639006) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426915254355) (lf 9298239989218691383372) (lf 65426915254355) (lf 65426915254355)) (node (lf 1080995317913796782) (lf 8707601870102859120652) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15369412773) (lf 3244417) (lf 15369412773) (lf 15369412773)) (node (lf 12953559213) (lf 116561655005256) (lf 12953559213) (lf 12953559213)) (node (lf 1117015867454570696) (lf 792718756500865044) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641074869) (lf 9076626824669780443150) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1543577607) (lf 16577847519) (lf 7674674279463350894614) (lf 1543577607)) (node (lf 61026184060943) (lf 1080958479508570156) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311039013063) (lf 1135019264605519902) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990891) (lf 1071975468972752984) (lf 1990891) (lf 1990891))) (node (node (lf 9961593105864873598982) (lf 3162407) (lf 9076770951952484466724) (lf 9961593105864873598982)) (node (lf 64325255864357) (lf 1080976068271767619) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 9298239976024551850036) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315742795) (lf 7969822176946659196936) (lf 7315742795) (lf 7315742795))) (node (node (lf 1261056277933621256) (lf 3473751) (lf 9003056051943247773766) (lf 1261056277933621256)) (node (lf 66524816023605) (lf 123156845821996) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804653084887) (lf 698139315229851656) (lf 135804653084887) (lf 135804653084887)) (node (lf 7584161841) (lf 7674737324360576057356) (lf 7584161841) (lf 7584161841))) (node (node (lf 8486322024707295297670) (lf 13422362659) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228243487) (lf 16107044942) (lf 4228243487) (lf 4228243487)) (node (lf 1826971) (lf 972859991139221526) (lf 1826971) (lf 1826971)) (node (lf 113038991888536552793096246) (lf 7969669061156398088212) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 11208417415) (lf 7584096321) (lf 9076734915458884042774) (lf 11208417415)) (node (lf 131403384938639) (lf 819754092724666420) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443769480) (lf 9150404810258172526636) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941733) (lf 6124949611188743929864) (lf 1941733) (lf 1941733))) (node (node (lf 14161207443) (lf 3375413) (lf 7674674293757002055728) (lf 14161207443)) (node (lf 134702322458773) (lf 1135024762163740739) (lf 134702322458773) (lf 134702322458773)) (node (lf 7718232147) (lf 9298239977124063477814) (lf 7718232147) (lf 7718232147)) (node (lf 132507057873069) (lf 8707836055084459556872) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 121506572181645) (lf 3514795) (lf 9003056061838852423768) (lf 121506572181645)) (node (lf 499763) (lf 100067638165556) (lf 499763) (lf 499763)) (node (lf 9076798002144061472918) (lf 698140415009931276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085498367919390896) (lf 8559955861018387841038) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15637717129) (lf 16107044931) (lf 15637717129) (lf 15637717129)) (node (lf 581699) (lf 138554572243056) (lf 581699) (lf 581699)) (node (lf 15101305045) (lf 1071946881670430756) (lf 15101305045) (lf 15101305045)) (node (lf 9150697582724241866934) (lf 7969786154746709934100) (lf 9150697582724241866934) (lf 9150697582724241866934))))) (node (node (node (node (lf 1204357) (lf 136905775554793) (lf 9002983966861419020308) (lf 1204357)) (node (lf 26941055131685) (lf 1008892084880957468) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834057990151) (lf 900815587817930782) (lf 47834057990151) (lf 47834057990151)) (node (lf 1843297) (lf 1098975076504469552) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3457291) (lf 7969786163542802956324) (lf 1155085)) (node (lf 12953460911) (lf 1116992771199623222) (lf 12953460911) (lf 12953460911)) (node (lf 14027432077) (lf 9298239971626505338924) (lf 14027432077) (lf 14027432077)) (node (lf 16577847527) (lf 8707529810309797806088) (lf 16577847527) (lf 16577847527))) (node (node (lf 1237015) (lf 3522881) (lf 9076843016143592292400) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 116558702215196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832836821) (lf 1135017065582280776) (lf 14832836821) (lf 14832836821)) (node (lf 1957999) (lf 8559955859918876213260) (lf 1957999) (lf 1957999))) (node (node (lf 1368227) (lf 3342711) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 138550679928886) (lf 1548349) (lf 1548349)) (node (lf 119311441764553) (lf 828747553117241358) (lf 119311441764553) (lf 119311441764553)) (node (lf 112434528969722038816768052) (lf 8707601871202370748430) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 9463472261) (lf 1024123) (lf 7305658333195195957270) (lf 9463472261)) (node (lf 6936768500368374268044) (lf 117653516083230) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166964745) (lf 1135012667535654942) (lf 48933166964745) (lf 48933166964745)) (node (lf 827459) (lf 1062958374113345606) (lf 827459) (lf 827459))) (node (node (lf 774704907278172292) (lf 3522845) (lf 8707755005684329529380) (lf 774704907278172292)) (node (lf 16308936883) (lf 109962102161480) (lf 16308936883) (lf 16308936883)) (node (lf 100949364581849158054887438) (lf 963865983540903982) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16712016103) (lf 9076545756577952743432) (lf 16712016103) (lf 16712016103))) (node (node (lf 3825393685) (lf 3539279) (lf 9003074058645175894072) (lf 3825393685)) (node (lf 9076653869361651925142) (lf 16107044894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 1135039055815114830) (lf 52232641372183) (lf 52232641372183)) (node (lf 7584211049) (lf 7969741114352389636108) (lf 7584211049) (lf 7584211049))) (node (node (lf 10846928735012479320070) (lf 10469531676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12685058205) (lf 136352864600136) (lf 12685058205) (lf 12685058205)) (node (lf 761931) (lf 972862741596012564) (lf 761931) (lf 761931)) (node (lf 134705544077493) (lf 9076689875064563744782) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2617368583) (lf 16510599358) (lf 9002839852772854530070) (lf 2617368583)) (node (lf 91276186993368266130636814) (lf 1135001675037114412) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502125705) (lf 1135023662652096542) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876069) (lf 1071984265065775208) (lf 1876069) (lf 1876069))) (node (node (lf 11678113930) (lf 3309863) (lf 9076843009546522525732) (lf 11678113930)) (node (lf 93091568025198314593337364) (lf 117653516173379) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078771784) (lf 8855301946572114755638) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 15906726059) (lf 7674737322161552801800) (lf 15906726059) (lf 15906726059))) (node (node (lf 1286299) (lf 3359067) (lf 8560262142076933308496) (lf 1286299)) (node (lf 106115288719541) (lf 98967723868206) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415255) (lf 792718755695558664) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192107217) (lf 8560262104693537964044) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15637733541) (lf 13691543628) (lf 15637733541) (lf 15637733541)) (node (lf 12819292335) (lf 123159530176596) (lf 12819292335) (lf 12819292335)) (node (lf 999920077649821850) (lf 1098963531296833558) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 136905775538359) (lf 7305649324896429572116) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1122313) (lf 3162371) (lf 9002983967960930648086) (lf 1122313)) (node (lf 8781442908838841073806) (lf 98961281540148) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5302214667) (lf 9150449846254446313516) (lf 5302214667) (lf 5302214667)) (node (lf 1876133) (lf 8559919828922833928200) (lf 1876133) (lf 1876133))) (node (node (lf 1946329107) (lf 3359031) (lf 7674737344151785357360) (lf 1946329107)) (node (lf 9002839869819446395028) (lf 1135030259721961539) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 9150503900445091135552) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091621) (lf 9003056017858387312648) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10551960965571011592206) (lf 3178857) (lf 9076861052532334362712) (lf 10551960965571011592206)) (node (lf 516139) (lf 12080234548) (lf 516139) (lf 516139)) (node (lf 5973401685) (lf 828747552983023628) (lf 5973401685) (lf 5973401685)) (node (lf 7986913395) (lf 6124994650483552600078) (lf 7986913395) (lf 7986913395))) (node (node (lf 15637880969) (lf 16912449603) (lf 15637880969) (lf 15637880969)) (node (lf 15369609417) (lf 7379472334386467536924) (lf 15369609417) (lf 15369609417)) (node (lf 14832804045) (lf 828753601303609382) (lf 14832804045) (lf 14832804045)) (node (lf 66528440393817) (lf 7969822183543728963604) (lf 66528440393817) (lf 66528440393817))))) (node (node (node (node (lf 1335431) (lf 136905775456441) (lf 9076843000750429503508) (lf 1335431)) (node (lf 59926672416805) (lf 1134992876326379548) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217821735768159698950) (lf 954862082686615582) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986944728738600517712) (lf 936849887965347896) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42334217805837) (lf 3162383) (lf 9002803831672416895012) (lf 42334217805837)) (node (lf 16174686381) (lf 918839882200670272) (lf 16174686381) (lf 16174686381)) (node (lf 15906480269) (lf 819750794927980590) (lf 15906480269) (lf 15906480269)) (node (lf 16577781927) (lf 7305586267904576503816) (lf 16577781927) (lf 16577781927))) (node (node (lf 5838725143) (lf 3260743) (lf 8560181064089500958776) (lf 5838725143)) (node (lf 101717107859607) (lf 138548935098396) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368533) (lf 8855401035659521736776) (lf 14564368533) (lf 14564368533)) (node (lf 110620845065368920025317422) (lf 9002686724887965515788) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10773132750418740527108) (lf 3219847) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8389140541) (lf 116561118134336) (lf 8389140541) (lf 8389140541)) (node (lf 136903762043081) (lf 1044920335231418382) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664576213) (lf 6789149494732342476814) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10000375941) (lf 8389566525) (lf 7674638250666331865110) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 138546787147806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 963880277192015902) (lf 57729796874249) (lf 57729796874249)) (node (lf 106994141370981130044981282) (lf 972891879123910736) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046286980775231620) (lf 3473695) (lf 8560226089090658467876) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 1080973872671359048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 7084369478396991160372) (lf 1712209) (lf 1712209)) (node (lf 16712016101) (lf 7969786148149640167432) (lf 16712016101) (lf 16712016101))) (node (node (lf 5973155863) (lf 3375445) (lf 8707800060372300988486) (lf 5973155863)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 9150666047623862812768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856716849) (lf 7305703363693911605260) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88859811120685952352403462) (lf 11543273516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980091037) (lf 117661435084876) (lf 16980091037) (lf 16980091037)) (node (lf 680011) (lf 738675561106538518) (lf 680011) (lf 680011)) (node (lf 9150688575524852891828) (lf 8781623034677966864398) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 4765048839) (lf 8389599329) (lf 8560181045397803286550) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 918829986596020270) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027399305) (lf 1135043453861691422) (lf 14027399305) (lf 14027399305)) (node (lf 7852630117) (lf 1099008061853302892) (lf 7852630117) (lf 7852630117))) (node (node (lf 1543675923) (lf 3457325) (lf 9076689888258703278118) (lf 1543675923)) (node (lf 99517816152213) (lf 963886874261880899) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353737) (lf 7896125297933001785398) (lf 132506252353737) (lf 132506252353737)) (node (lf 1071986469458493610) (lf 9002902895471056437256) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10478164980977407000588) (lf 3490139) (lf 8781695128555888640080) (lf 10478164980977407000588)) (node (lf 136902151184567) (lf 112161863598126) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804653068487) (lf 972862740790706184) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507191877809) (lf 8707908114877520871436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416508041) (lf 14228414548) (lf 12416508041) (lf 12416508041)) (node (lf 4362543153) (lf 123159664394326) (lf 4362543153) (lf 4362543153)) (node (lf 8389402717) (lf 828752501791981604) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440087) (lf 8707601874500905631764) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 13490004103) (lf 3293443) (lf 9003056025554968707094) (lf 13490004103)) (node (lf 1450033) (lf 1080962874132160564) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 7896107278036934131756) (lf 1679437) (lf 1679437)) (node (lf 7047274567) (lf 6493893499862860808200) (lf 7047274567) (lf 7047274567))) (node (node (lf 5704491029) (lf 3178809) (lf 8781541988576371720240) (lf 5704491029)) (node (lf 31339772796967) (lf 1135039055815114819) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327403610133) (lf 1135012667535769664) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104396091565) (lf 9076861008551869251592) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 15101075613) (lf 3309929) (lf 9003074085033454960744) (lf 15101075613)) (node (lf 94905178124558540946620442) (lf 131953475846196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973401673) (lf 1044920335097200652) (lf 5973401673) (lf 5973401673)) (node (lf 16577880275) (lf 7969669057857863204878) (lf 16577880275) (lf 16577880275))) (node (node (lf 1044936279761125512) (lf 810737553593761820) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15369576581) (lf 819740899323330588) (lf 15369576581) (lf 15369576581)) (node (lf 14832738461) (lf 1044926383417786406) (lf 14832738461) (lf 14832738461)) (node (lf 66528440295513) (lf 7969885233938512265236) (lf 66528440295513) (lf 66528440295513)))))) (node (node (node (node (node (lf 90117) (lf 66528306077785) (lf 7969930269934786052116) (lf 90117)) (node (lf 11745468587) (lf 900809546141335580) (lf 11745468587) (lf 11745468587)) (node (lf 125358017413252) (lf 9150485866255372320796) (lf 125358017413252) (lf 125358017413252)) (node (lf 6510338079) (lf 828759098861748272) (lf 6510338079) (lf 6510338079))) (node (node (lf 80396297311661228071944203) (lf 3547567) (lf 7305658340891777351716) (lf 80396297311661228071944203)) (node (lf 1369129474381430828) (lf 100060793167926) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14027432139) (lf 963864884029276204) (lf 14027432139) (lf 14027432139)) (node (lf 7986798663) (lf 5534689829625983565832) (lf 7986798663) (lf 7986798663))) (node (node (lf 117110136348821) (lf 3440955) (lf 8707800048277673082928) (lf 117110136348821)) (node (lf 30239992635415) (lf 95667980976156) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262509879316) (lf 8855446067257749012544) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104127393965) (lf 8559928838321111941132) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1835200) (lf 3482023) (lf 1835200) (lf 1835200)) (node (lf 1564851) (lf 112162400469046) (lf 1564851) (lf 1564851)) (node (lf 5973385289) (lf 698140415144149006) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867093) (lf 6125057700878335901710) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1089541) (lf 136904835801273) (lf 6789140491931134230550) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 100066497314846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035945575462789254) (lf 100060793061406) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15101305049) (lf 1071957876786708536) (lf 15101305049) (lf 15101305049))) (node (node (lf 95118293049483) (lf 3408153) (lf 8560118002699601379364) (lf 95118293049483)) (node (lf 3691421747) (lf 1080969474624847936) (lf 3691421747) (lf 3691421747)) (node (lf 44535523106831) (lf 9150449847353957941294) (lf 44535523106831) (lf 44535523106831)) (node (lf 13282196226605860044900) (lf 6493992579054663139336) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 100065692762246) (lf 3391821) (lf 9002947957855609290808) (lf 100065692762246)) (node (lf 135801968418967) (lf 12885426206) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406036) (lf 1080976068271784012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194287) (lf 7674584201973245181964) (lf 16175194287) (lf 16175194287))) (node (node (lf 12148121765) (lf 3539325) (lf 12148121765) (lf 12148121765)) (node (lf 8389107757) (lf 138551351017536) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905638600) (lf 698140415546802196) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104933028021) (lf 7969822180245194080270) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1351813) (lf 139104597278908) (lf 9002803823975835500566) (lf 1351813)) (node (lf 34637904994343) (lf 963864884029186092) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564270279) (lf 963882476215304222) (lf 14564270279) (lf 14564270279)) (node (lf 1925351) (lf 1107999867945271376) (lf 1925351) (lf 1925351))) (node (node (lf 43433863667727) (lf 3227941) (lf 8560262117887677497380) (lf 43433863667727)) (node (lf 64324987412517) (lf 954875276826345539) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434569) (lf 9298023803242437673012) (lf 62127843434569) (lf 62127843434569)) (node (lf 9150666052579048063176) (lf 9076590792574226530312) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1261056275651919880) (lf 3359063) (lf 9002983994349209714758) (lf 1261056275651919880)) (node (lf 66524816023607) (lf 11543363628) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804250415315) (lf 129752774959212) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584194609) (lf 9076590794773249785868) (lf 7584194609) (lf 7584194609))) (node (node (lf 15503646887) (lf 12214362166) (lf 15503646887) (lf 15503646887)) (node (lf 4362592287) (lf 14227767374) (lf 4362592287) (lf 4362592287)) (node (lf 1810587) (lf 936833944711200790) (lf 1810587) (lf 1810587)) (node (lf 65428660084791) (lf 6789077440436839301140) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 10134610055) (lf 8121098337) (lf 8560226081394077073430) (lf 10134610055)) (node (lf 96218744414351) (lf 1116988373153112110) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013001) (lf 7527082324569524437036) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908965) (lf 1108019659154571380) (lf 1908965) (lf 1908965))) (node (node (lf 12013707411) (lf 3211569) (lf 8707908129171172032550) (lf 12013707411)) (node (lf 134702591025301) (lf 1008923970718318659) (lf 134702591025301) (lf 134702591025301)) (node (lf 1080987069898653896) (lf 8265105215404137693238) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 68726792233005) (lf 9002947931467330224136) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12684861589) (lf 3440993) (lf 9076861048134287851600) (lf 12684861589)) (node (lf 16711688377) (lf 131953073193006) (lf 16711688377) (lf 16711688377)) (node (lf 8191327264458147414166) (lf 1107970729612066824) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919587536) (lf 6051198666989325418510) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15637815461) (lf 15033172035) (lf 15637815461) (lf 15637815461)) (node (lf 12953559217) (lf 136354475212896) (lf 12953559217) (lf 12953559217)) (node (lf 8389369933) (lf 972867689868099620) (lf 8389369933) (lf 8389369933)) (node (lf 16577781975) (lf 6789194534027151147028) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8120901689) (lf 9076734914359372414996) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 85767142006812) (lf 15772016811) (lf 15772016811)) (node (lf 47834058006599) (lf 9150666010240467468316) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101321431) (lf 1044931880975925296) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624270987) (lf 3227913) (lf 6789194542823244169252) (lf 13624270987)) (node (lf 11879702701) (lf 1008906378532118582) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871693) (lf 9150593961442522431532) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577798375) (lf 7674512142180183867400) (lf 16577798375) (lf 16577798375))) (node (node (lf 954862087049461892) (lf 3375425) (lf 8707836077074692112432) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 109961632350236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416787) (lf 9298239982621621616704) (lf 16443416787) (lf 16443416787)) (node (lf 9298240007368015970476) (lf 6493920523659648335884) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 352291) (lf 3252619) (lf 352291) (lf 352291)) (node (lf 1466523) (lf 123157516910646) (lf 1466523) (lf 1466523)) (node (lf 8120901705) (lf 738668412469018638) (lf 8120901705) (lf 8120901705)) (node (lf 68727329169461) (lf 7674584203072756809742) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1409392645) (lf 9187586568371679461560) (lf 8560027923010472411158) (lf 1409392645)) (node (lf 97318390243469) (lf 112155286855710) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874311) (lf 1135007169977434142) (lf 57729796874311) (lf 57729796874311)) (node (lf 843877) (lf 972886381565771846) (lf 843877) (lf 843877))) (node (node (lf 112710479093893) (lf 3440925) (lf 7674737337554715590692) (lf 112710479093893)) (node (lf 7717969971) (lf 1135012670153392192) (lf 7717969971) (lf 7717969971)) (node (lf 61028197523471) (lf 9298059828740921819182) (lf 61028197523471) (lf 61028197523471)) (node (lf 13282196226605860028488) (lf 9076536749378697986056) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 117659959222406) (lf 3359055) (lf 9076770962947600744504) (lf 117659959222406)) (node (lf 135801968320663) (lf 14227767326) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 9298276018015710412876) (lf 65426915254343) (lf 65426915254343)) (node (lf 1974385) (lf 9002749775282748817420) (lf 1974385) (lf 1974385))) (node (node (lf 125906229502117) (lf 3342721) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559197) (lf 117661166649416) (lf 12953559197) (lf 12953559197)) (node (lf 1117015867454554312) (lf 828747553519894548) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104664461525) (lf 7674737325460087685134) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2617319431) (lf 16577847487) (lf 7969822184643240591382) (lf 2617319431)) (node (lf 25841409253391) (lf 1080958476085649452) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035271) (lf 117653516173342) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925283) (lf 1098997066737025112) (lf 1925283) (lf 1925283))) (node (node (lf 95667109314694) (lf 3211559) (lf 8707908128071660404772) (lf 95667109314694)) (node (lf 64325255864341) (lf 1117004865827602499) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192777) (lf 9298276004821570879540) (lf 62128917192777) (lf 62128917192777)) (node (lf 109412288176133265261412394) (lf 8560117987306438590472) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1269787) (lf 3490135) (lf 9076843028238220197958) (lf 1269787)) (node (lf 8120639541) (lf 131952938975276) (lf 8120639541) (lf 8120639541)) (node (lf 122610110881943) (lf 698140414741495816) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129454063665) (lf 7969885229540465754124) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879637157) (lf 13423108168) (lf 11879637157) (lf 11879637157)) (node (lf 12953575607) (lf 16643981390) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 1044920335768289302) (lf 1728715) (lf 1728715)) (node (lf 13798700558169410289718) (lf 8707538824106122330132) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13355901063) (lf 1729450434685173856) (lf 8560262110191096102934) (lf 13355901063)) (node (lf 131404458745999) (lf 900818892459933748) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663051) (lf 864785691690139692) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 6493884492663606050824) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161436819) (lf 3391797) (lf 7969822198936891752496) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 1080987066810892384) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 9298276005921082507318) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639757) (lf 9002983960264349253640) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 8117414155484147122316) (lf 3162467) (lf 9076843038133824847960) (lf 8117414155484147122316)) (node (lf 499755) (lf 105565196386356) (lf 499755) (lf 499755)) (node (lf 1777753) (lf 738675560435449868) (lf 1777753) (lf 1777753)) (node (lf 1085498367650955440) (lf 9002677718788222386190) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12416589961) (lf 16644333688) (lf 12416589961) (lf 12416589961)) (node (lf 614467) (lf 138555109113976) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 1098968479434702884) (lf 15101305037) (lf 15101305037)) (node (lf 2039929) (lf 9002803822876323872788) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1335429) (lf 136905775554777) (lf 9076770943156391444500) (lf 1335429)) (node (lf 24741897609229) (lf 1080953531236483100) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821735768226848834) (lf 95662746484766) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6510338137) (lf 1107982275759226928) (lf 6510338137) (lf 6510338137))) (node (node (lf 24740957888523) (lf 3178765) (lf 8560081973902582349860) (lf 24740957888523)) (node (lf 16174686383) (lf 1135007172595253302) (lf 16174686383) (lf 16174686383)) (node (lf 130306155323533) (lf 9298276000423524368428) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911047) (lf 9076464691784659927048) (lf 16040911047) (lf 16040911047))) (node (node (lf 2080563219) (lf 3547567) (lf 9076861030542101807152) (lf 2080563219)) (node (lf 135802102669491) (lf 117658213859356) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007239381) (lf 9150539933640156676168) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856700463) (lf 6124994649384040972300) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1400995) (lf 3424633) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 109964048269376) (lf 4362575925) (lf 4362575925)) (node (lf 136903762043093) (lf 891797947900542990) (lf 136903762043093) (lf 136903762043093)) (node (lf 139104933028083) (lf 8781388847497343172622) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 10000343173) (lf 2072701) (lf 7969741119849947774998) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 123151745310750) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259986953) (lf 918844280247222302) (lf 57729259986953) (lf 57729259986953)) (node (lf 827427) (lf 1071965573368102982) (lf 827427) (lf 827427))) (node (node (lf 918820095354028164) (lf 3359007) (lf 8781541981979301953572) (lf 918820095354028164)) (node (lf 12282388627) (lf 109956397858883) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465358) (lf 1116988373153202222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905372803301) (lf 6789194527430081380360) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5972877333) (lf 3178833) (lf 9076861034940148318264) (lf 5972877333)) (node (lf 9076626847213796245654) (lf 16643981342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1135043453861691470) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856913489) (lf 8560036924712169029644) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10847144912193109418018) (lf 1335326) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16980091061) (lf 138551887888456) (lf 16980091061) (lf 16980091061)) (node (lf 778323) (lf 1044920335634071572) (lf 778323) (lf 778323)) (node (lf 9298276040563618513108) (lf 9076734911060837531662) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 4764852231) (lf 15973728446) (lf 9076626829067826954262) (lf 4764852231)) (node (lf 91277957943850287122169894) (lf 810743594935025710) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147913) (lf 1008923970718318622) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726437) (lf 1099005862830047336) (lf 7315726437) (lf 7315726437))) (node (node (lf 11678113926) (lf 3326247) (lf 9076861023945032040484) (lf 11678113926)) (node (lf 93091568025198314593222676) (lf 131948912164931) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396716473473078755400) (lf 9150449851752004452406) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040943819) (lf 7969885227341442498568) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269907) (lf 3391835) (lf 8707836094666878156880) (lf 1269907)) (node (lf 12416639157) (lf 100067235512366) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 828747552714588168) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507192107185) (lf 8707836057283482812428) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416589991) (lf 13690830915) (lf 12416589991) (lf 12416589991)) (node (lf 1564855) (lf 131955623329876) (lf 1564855) (lf 1564855)) (node (lf 1810525) (lf 1107970730551590934) (lf 1810525) (lf 1810525)) (node (lf 16712130791) (lf 7674584206371291693076) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4899020807) (lf 3187075) (lf 9076770944255903072278) (lf 4899020807)) (node (lf 8781505959783715651726) (lf 954862087988478004) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772262603) (lf 9298023798844391161900) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 8707493781512778776584) (lf 1892455) (lf 1892455))) (node (node (lf 46731190509587) (lf 3408183) (lf 7969885249331675054128) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 1117024659922944112) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 9298077853035035983936) (lf 16309182611) (lf 16309182611)) (node (lf 132507057823949) (lf 9076842994153359736840) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10551960982613777399830) (lf 3211625) (lf 9076870059731589120088) (lf 10551960982613777399830)) (node (lf 1007679) (lf 116560312827956) (lf 1007679) (lf 1007679)) (node (lf 66526963769431) (lf 891797947766325260) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577896691) (lf 6493929531958414721038) (lf 16577896691) (lf 16577896691))) (node (node (lf 828759099600830600) (lf 85766403506204) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758963845) (lf 7379481341585722294300) (lf 13758963845) (lf 13758963845)) (node (lf 16980353237) (lf 891803996086911014) (lf 16980353237) (lf 16980353237)) (node (lf 8121147497) (lf 8707691946493453205524) (lf 8121147497) (lf 8121147497))))) (node (node (node (node (lf 1204363) (lf 136905775325369) (lf 9003074038853966594068) (lf 1204363)) (node (lf 59926672416781) (lf 94568939094046) (lf 59926672416781) (lf 59926672416781)) (node (lf 118210990497927) (lf 1116991671687872542) (lf 118210990497927) (lf 118210990497927)) (node (lf 123710025179345) (lf 972878684984377400) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9887652997285959254020) (lf 3211535) (lf 9076590807967389319204) (lf 9887652997285959254020)) (node (lf 132504104607917) (lf 105558351306816) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898132620) (lf 8264961095818015064110) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15503777959) (lf 7674521149379438624776) (lf 15503777959) (lf 15503777959))) (node (node (lf 5838921751) (lf 3293511) (lf 8707755016679445807160) (lf 5838921751)) (node (lf 135802102669479) (lf 11543085086) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771093) (lf 9150548940839411433544) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194347) (lf 6125057699778824273932) (lf 16175194347) (lf 16175194347))) (node (node (lf 10773348927599370608674) (lf 3375485) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4094074925) (lf 117660629778496) (lf 4094074925) (lf 4094074925)) (node (lf 123709622493385) (lf 1062934733740933134) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664576181) (lf 9076545759876487626766) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074117765) (lf 114852565098911132447113276) (lf 7969786155846221561878) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 783720904101576748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745161) (lf 1080973869248479262) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892581) (lf 1044949473161969744) (lf 1892581) (lf 1892581))) (node (node (lf 918828892453707908) (lf 3490079) (lf 8707800041680603316260) (lf 918828892453707908)) (node (lf 1482805) (lf 1080973869248479299) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 9150404814656219037748) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905372803273) (lf 8560081958509419560968) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3825377289) (lf 3391829) (lf 9002947965552190685254) (lf 3825377289)) (node (lf 35737953558581) (lf 100067101294636) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511405016791359471638) (lf 9298240000213807661152) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584194665) (lf 7969786150348663422988) (lf 7584194665) (lf 7584194665))) (node (node (lf 12282355879) (lf 11678277678) (lf 12282355879) (lf 12282355879)) (node (lf 9298023808193998979228) (lf 123158993305676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 104576584825608356753915930) (lf 747682760361295894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298262528114529304756) (lf 9076770939857856561166) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 9597689991) (lf 8389599297) (lf 8707754997987748134934) (lf 9597689991)) (node (lf 97318524510375) (lf 95668451000366) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638143177) (lf 6641611587432091074604) (lf 15638143177) (lf 15638143177)) (node (lf 7315693605) (lf 1108015258624950299) (lf 7315693605) (lf 7315693605))) (node (node (lf 3422724115) (lf 3359023) (lf 8707800042780114944038) (lf 3422724115)) (node (lf 134702322573461) (lf 1008922871206674499) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 8855355989767643299894) (lf 123159329734856) (lf 123159329734856)) (node (lf 1941613) (lf 9076689871766028861448) (lf 1941613) (lf 1941613))) (node (node (lf 10478164998020038606868) (lf 3539291) (lf 9003056057440805912656) (lf 10478164998020038606868)) (node (lf 16711622839) (lf 11677581358) (lf 16711622839) (lf 16711622839)) (node (lf 122609976533143) (lf 1044920334828765192) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057856721) (lf 9003056020057410568204) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15637880999) (lf 14227767363) (lf 15637880999) (lf 15637880999)) (node (lf 11806208975238779568176) (lf 131955757547606) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510321693) (lf 891802896575283236) (lf 6510321693) (lf 6510321693)) (node (lf 136905775440055) (lf 7305658332095684329492) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 13490004101) (lf 3326211) (lf 9076843001849941131286) (lf 13490004101)) (node (lf 35737416622125) (lf 1116991674574110772) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162573) (lf 8855337969871575646252) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274535) (lf 8559928836122088685576) (lf 7047274535) (lf 7047274535))) (node (node (lf 5704687637) (lf 3277113) (lf 9002902917461288992816) (lf 5704687637)) (node (lf 34638441930791) (lf 1135043456478969976) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308438262711230546) (lf 8855392024062220468288) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 132507057627309) (lf 5534662810227242549260) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1573020) (lf 3342697) (lf 9076861061328427384936) (lf 1573020)) (node (lf 1564861) (lf 136351522422836) (lf 1564861) (lf 1564861)) (node (lf 8120901719) (lf 1062934733606715404) (lf 8120901719) (lf 8120901719)) (node (lf 16577880243) (lf 8559964868217642598414) (lf 16577880243) (lf 16577880243))) (node (node (lf 1044936280432230536) (lf 810733699330375708) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15369674957) (lf 9150404801462079504412) (lf 15369674957) (lf 15369674957)) (node (lf 16980353181) (lf 1062940781927301158) (lf 16980353181) (lf 16980353181)) (node (lf 66528440295481) (lf 8560181044298291658772) (lf 66528440295481) (lf 66528440295481)))))) (node (node (node (node (node (lf 286725) (lf 66528306077753) (lf 8560226080294565445652) (lf 286725)) (node (lf 11611234443) (lf 900805692213452828) (lf 11611234443) (lf 11611234443)) (node (lf 125358554284164) (lf 1080949679992717340) (lf 125358554284164) (lf 125358554284164)) (node (lf 6376054863) (lf 891809493645049904) (lf 6376054863) (lf 6376054863))) (node (node (lf 9597722763) (lf 3383707) (lf 7674593222366639472676) (lf 9597722763)) (node (lf 1369155862660497452) (lf 954863182198366262) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 130306155323595) (lf 1080958476085739564) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986798631) (lf 6493920521460625080328) (lf 7986798631) (lf 7986798631))) (node (node (lf 810733704834072708) (lf 3473723) (lf 8781587024572645507120) (lf 810733704834072708)) (node (lf 34638307581975) (lf 98966515908636) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262711230484) (lf 9150593972437638709312) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9298240007368016167116) (lf 8707502790911056789516) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 15033958556) (lf 3195253) (lf 15033958556) (lf 15033958556)) (node (lf 1564843) (lf 12214452278) (lf 1564843) (lf 1564843)) (node (lf 8120901717) (lf 675618017685717006) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867061) (lf 6493992582353198022670) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 872488965) (lf 1121531563521933528) (lf 7305649325995941199894) (lf 872488965)) (node (lf 90673421238057828838834188) (lf 105557613084702) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 126458200121478) (lf 1008906378532012062) (lf 126458200121478) (lf 126458200121478)) (node (lf 15101305041) (lf 1098979474550980664) (lf 15101305041) (lf 15101305041))) (node (node (lf 112710479093899) (lf 3424537) (lf 8781478931584518651940) (lf 112710479093899)) (node (lf 3557187603) (lf 1080969471201927232) (lf 3557187603) (lf 3557187603)) (node (lf 61028331806735) (lf 9298023799943902789678) (lf 61028331806735) (lf 61028331806735)) (node (lf 13282160193960349040712) (lf 7305649318299359805448) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117657878806662) (lf 3440973) (lf 9076734934150581715000) (lf 117657878806662)) (node (lf 105015642742935) (lf 13422362654) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1135019264605536332) (lf 1761367) (lf 1761367)) (node (lf 16040943791) (lf 7969732107153134878732) (lf 16040943791) (lf 16040943791))) (node (node (lf 11611185285) (lf 3383707) (lf 11611185285) (lf 11611185285)) (node (lf 8389107741) (lf 112163608428616) (lf 8389107741) (lf 8389107741)) (node (lf 1117015867454570708) (lf 738675560972320788) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905641205973) (lf 8560117990604973473806) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1105927) (lf 139104060407996) (lf 9076590800270807924758) (lf 1105927)) (node (lf 26941189316623) (lf 1008900885470511148) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012103) (lf 1080976068271767582) (lf 15638012103) (lf 15638012103)) (node (lf 1990887) (lf 1044953871208480856) (lf 1990887) (lf 1990887))) (node (node (lf 9961448981879698046982) (lf 3260709) (lf 8707836070477622345764) (lf 9961448981879698046982)) (node (lf 64324987412501) (lf 963882476215304259) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192783) (lf 9298113875234985246772) (lf 62128917192783) (lf 62128917192783)) (node (lf 1925227) (lf 7305739390291907379208) (lf 1925227) (lf 1925227))) (node (node (lf 1261056277933637652) (lf 3408215) (lf 9076770970644182138950) (lf 1261056277933637652)) (node (lf 8120639543) (lf 116559775957036) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 698134917183275016) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129722499121) (lf 7305739392490930634764) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 15503515783) (lf 12886237248) (lf 15503515783) (lf 15503515783)) (node (lf 4228309039) (lf 14362001486) (lf 4228309039) (lf 4228309039)) (node (lf 1827027) (lf 972859988789911574) (lf 1827027) (lf 1827027)) (node (lf 13798705064518622167126) (lf 7305586274501646270484) (lf 13798705064518622167126) (lf 13798705064518622167126)))) (node (node (node (lf 11208351879) (lf 8121098305) (lf 8707800033984021921814) (lf 11208351879)) (node (lf 131403384971431) (lf 1135002771931029550) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035209) (lf 7822230229749414133804) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 5239505895649074839560) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161191059) (lf 3244337) (lf 9076843010646034153510) (lf 14161191059)) (node (lf 103915996881045) (lf 1080981565829988419) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 8855401025763917086774) (lf 1728595) (lf 1728595)) (node (lf 139104396091627) (lf 9076734907762302648328) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12684861581) (lf 3473761) (lf 9076897076931306881104) (lf 12684861581)) (node (lf 1116998273120780468) (lf 136351119769646) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9076798002144061571222) (lf 698136016963354636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367919587504) (lf 6789068429939049660430) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12416491657) (lf 16107044899) (lf 12416491657) (lf 12416491657)) (node (lf 12953526449) (lf 138553498501216) (lf 12953526449) (lf 12953526449)) (node (lf 6241755165) (lf 1044925283906158628) (lf 6241755165) (lf 6241755165)) (node (lf 16577781943) (lf 7305703368091958116372) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1106053) (lf 66527500640313) (lf 8560262109091584475156) (lf 1106053)) (node (lf 8633859947400709554314) (lf 954848888547205148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 47833655336967) (lf 900814488306286622) (lf 47833655336967) (lf 47833655336967)) (node (lf 1843423) (lf 1062946279485440048) (lf 1843423) (lf 1843423))) (node (node (lf 13624500363) (lf 3293449) (lf 7305703376888051138596) (lf 13624500363)) (node (lf 106114751783085) (lf 1080963977066709046) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832771277) (lf 9298167914032467279916) (lf 14832771277) (lf 14832771277)) (node (lf 15638257863) (lf 7969660047360073564168) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822230220957683957892) (lf 3408193) (lf 9076770958549554233392) (lf 7822230220957683957892)) (node (lf 93696104703966975552176150) (lf 112160655638556) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916693) (lf 9298276011418640646208) (lf 14295916693) (lf 14295916693)) (node (lf 9298226494919463764140) (lf 7674512144379207122956) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 417827) (lf 3277175) (lf 417827) (lf 417827)) (node (lf 1400987) (lf 131953610063926) (lf 1400987) (lf 1400987)) (node (lf 103972048137830297584173128) (lf 747682759824424974) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 112434676557187077582389332) (lf 7969732108252646506510) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 2483134469) (lf 1121531562716496056) (lf 8707601875600417259542) (lf 2483134469)) (node (lf 130304007577741) (lf 5235040286) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120453641) (lf 1080969471201902622) (lf 44535120453641) (lf 44535120453641)) (node (lf 876645) (lf 1044943975603830854) (lf 876645) (lf 876645))) (node (node (lf 112711552835717) (lf 3473693) (lf 7969885242734605287460) (lf 112711552835717)) (node (lf 12282405043) (lf 1135012667535679552) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465414) (lf 8855355985369596788782) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803303) (lf 6494001586253917896712) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 963870385950048390) (lf 3408207) (lf 8707908139066776682552) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 14362001438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 1135023662652096590) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856946281) (lf 6494001588452941152268) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8412526040113556504708) (lf 109962102112323) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980123837) (lf 123158724870216) (lf 16980123837) (lf 16980123837)) (node (lf 778333) (lf 891797948303196180) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 7969885230639977381902) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4764803079) (lf 16510730462) (lf 8560117995003019984918) (lf 4764803079)) (node (lf 34637770711055) (lf 1116987276527599660) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614601) (lf 131948912164894) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990819) (lf 1108004265991782488) (lf 1990819) (lf 1990819))) (node (node (lf 9597698182) (lf 3227943) (lf 8781695104366632828964) (lf 9597698182)) (node (lf 64324987297813) (lf 1135019264605519939) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716465226540220488) (lf 7822284278442500816950) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16040960235) (lf 8707691939896383438856) (lf 16040960235) (lf 16040960235))) (node (node (lf 237595) (lf 3539287) (lf 9076861042636729712710) (lf 237595)) (node (lf 8120705081) (lf 136350985551916) (lf 8120705081) (lf 8120705081)) (node (lf 135804250415303) (lf 738675560167014408) (lf 135804250415303) (lf 135804250415303)) (node (lf 7583965233) (lf 8560181039900245147660) (lf 7583965233) (lf 7583965233))) (node (node (lf 12416508069) (lf 13422362691) (lf 12416508069) (lf 12416508069)) (node (lf 12953575599) (lf 16912449614) (lf 12953575599) (lf 12953575599)) (node (lf 1728667) (lf 1062934734277804054) (lf 1728667) (lf 1728667)) (node (lf 16712130803) (lf 6125057704176870785044) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 13356032135) (lf 1729450434685173824) (lf 8707836062781040951318) (lf 13356032135)) (node (lf 7010555477762724118670) (lf 900818886352986164) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5302231115) (lf 7822284272944942678060) (lf 5302231115) (lf 5302231115)) (node (lf 2007269) (lf 7305541231908302716936) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 3424565) (lf 8560118009296671146032) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 1080987063388209219) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 918839882334961728) (lf 16309199059) (lf 16309199059)) (node (lf 139104127639725) (lf 9076770936559321677832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 34636696838159) (lf 3195235) (lf 8781713147352444665944) (lf 34636696838159)) (node (lf 1007677) (lf 109963242962996) (lf 1007677) (lf 1007677)) (node (lf 53332287348821) (lf 747682759690207244) (lf 53332287348821) (lf 53332287348821)) (node (lf 1085497268139327664) (lf 9076464695083194810382) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15637881009) (lf 16643981379) (lf 15637881009) (lf 15637881009)) (node (lf 680003) (lf 85767141703708) (lf 680003) (lf 680003)) (node (lf 16980386013) (lf 1107975678689460260) (lf 16980386013) (lf 16980386013)) (node (lf 8121147509) (lf 7305739396888977145876) (lf 8121147509) (lf 8121147509))))) (node (node (node (node (lf 1138823) (lf 136905775554745) (lf 8707908119275567382548) (lf 1138823)) (node (lf 33538393350181) (lf 1080949679992627228) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217785703672605851654) (lf 1135002771930857502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510321745) (lf 891813891691561016) (lf 6510321745) (lf 6510321745))) (node (node (lf 42333143932939) (lf 3195149) (lf 8707655926492527198244) (lf 42333143932939)) (node (lf 132504104607919) (lf 1135007169977540662) (lf 132504104607919) (lf 132504104607919)) (node (lf 15906611405) (lf 7084369475098456277038) (lf 15906611405) (lf 15906611405)) (node (lf 16040911015) (lf 6493929528659879837704) (lf 16040911015) (lf 16040911015))) (node (node (lf 3691175955) (lf 3162439) (lf 7674737348549831868472) (lf 3691175955)) (node (lf 105015777091735) (lf 131951865233436) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510599237781) (lf 9298113886230101524552) (lf 121510599237781) (lf 121510599237781)) (node (lf 61030076637231) (lf 6493929530858903093260) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1466531) (lf 3449251) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 112163071557696) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509769) (lf 936833944174329870) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641320661) (lf 9002749776382260445198) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 11074084997) (lf 8389566573) (lf 6789194535126662774806) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 131948912074782) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333810761) (lf 109956397858846) (lf 57730333810761) (lf 57730333810761)) (node (lf 843843) (lf 1098987171132375110) (lf 843843) (lf 843843))) (node (node (lf 918828891447050372) (lf 3408159) (lf 9002902910864219226148) (lf 918828891447050372)) (node (lf 16308953267) (lf 954873077803057219) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929432590) (lf 9150666020136072118318) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175145189) (lf 7305703361494888349704) (lf 16175145189) (lf 16175145189))) (node (node (lf 3825393673) (lf 3244369) (lf 7969930297422576746566) (lf 3825393673)) (node (lf 9076653869361651826838) (lf 16912449566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 9150666041026793046100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856913457) (lf 8707610877302113878028) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10847144907794593103878) (lf 548894) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12684992669) (lf 13690847308) (lf 12684992669) (lf 12684992669)) (node (lf 778315) (lf 1062934734143586324) (lf 778315) (lf 778315)) (node (lf 9298276040563618513076) (lf 8560262105793049591822) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 2617434119) (lf 135255903944894) (lf 7674737329858134196246) (lf 2617434119)) (node (lf 91277957880799342247591950) (lf 864786790463569966) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14564335817) (lf 1117024657037197342) (lf 14564335817) (lf 14564335817)) (node (lf 7852597349) (lf 1108013062084804712) (lf 7852597349) (lf 7852597349))) (node (node (lf 95667109314694) (lf 3375405) (lf 7305703377987562766374) (lf 95667109314694)) (node (lf 101716973740197) (lf 136347495546947) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556937) (lf 9298023804341949300790) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943787) (lf 8560181037701221892104) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269899) (lf 3440987) (lf 9076770976141740277840) (lf 1269899)) (node (lf 136901614297269) (lf 105564793733166) (lf 136901614297269) (lf 136901614297269)) (node (lf 118211661586583) (lf 891797947497889800) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192074449) (lf 9002983962463372509196) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879637129) (lf 1335374) (lf 11879637129) (lf 11879637129)) (node (lf 1564847) (lf 136353669906516) (lf 1564847) (lf 1564847)) (node (lf 6510321749) (lf 747687708499165220) (lf 6510321749) (lf 6510321749)) (node (lf 16712130775) (lf 7969732111551181389844) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 4899020805) (lf 3195139) (lf 8707908120375079010326) (lf 4899020805)) (node (lf 8781505959783715618958) (lf 963869282075697204) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980235) (lf 7527172396562072010796) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 9076428662987640897544) (lf 7449944167) (lf 7449944167))) (node (node (lf 1946329093) (lf 3424567) (lf 8560181059691454447664) (lf 1946329093)) (node (lf 9002857885867424645268) (lf 1117024657037197379) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089988771796639890) (lf 1080969471202017344) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507057823917) (lf 8781713103371979554824) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10551960982613777399822) (lf 3228009) (lf 9076897081329353392216) (lf 10551960982613777399822)) (node (lf 417835) (lf 117659824472116) (lf 417835) (lf 417835)) (node (lf 6510288983) (lf 936833944040112140) (lf 6510288983) (lf 6510288983)) (node (lf 16443662547) (lf 6789077437138304417806) (lf 16443662547) (lf 16443662547))) (node (node (lf 1044936280432230564) (lf 774708756574732316) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15369674953) (lf 7084360458003596869660) (lf 15369674953) (lf 15369674953)) (node (lf 14832803997) (lf 936839992360697894) (lf 14832803997) (lf 14832803997)) (node (lf 8121147481) (lf 9002839851673342902292) (lf 8121147481) (lf 8121147481))))) (node (node (node (node (lf 1335435) (lf 136905641238745) (lf 9076861015148939018260) (lf 1335435)) (node (lf 33538124849165) (lf 95662008287262) (lf 33538124849165) (lf 33538124849165)) (node (lf 126458200129735) (lf 1135006070465789982) (lf 126458200129735) (lf 126458200129735)) (node (lf 15101321433) (lf 972878682836893752) (lf 15101321433) (lf 15101321433))) (node (node (lf 9887797112474035109892) (lf 3244303) (lf 7305739405685070168100) (lf 9887797112474035109892)) (node (lf 16174817457) (lf 954868679756505152) (lf 16174817457) (lf 16174817457)) (node (lf 44535523139655) (lf 8855256906177794457646) (lf 44535523139655) (lf 44535523139655)) (node (lf 1908841) (lf 7969669054559328321544) (lf 1908841) (lf 1908841))) (node (node (lf 30238650327059) (lf 3342663) (lf 9076689898154307928120) (lf 30238650327059)) (node (lf 135802102669463) (lf 11677319198) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443482325) (lf 9298122893429356281928) (lf 16443482325) (lf 16443482325)) (node (lf 132507192090799) (lf 6493992581253686394892) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10773348923200854310916) (lf 3391869) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4094074909) (lf 123158187999296) (lf 4094074909) (lf 4094074909)) (node (lf 136904298930389) (lf 1071941932995690510) (lf 136904298930389) (lf 136904298930389)) (node (lf 134706483601589) (lf 6789194530728616263694) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1155205) (lf 139104664527037) (lf 8560081966206000955414) (lf 1155205)) (node (lf 1433647) (lf 810742501865848876) (lf 1433647) (lf 1433647)) (node (lf 12101532535098593321030) (lf 1117002666804314142) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1925349) (lf 1062963871671484496) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3522847) (lf 8781587017975575740452) (lf 1171471)) (node (lf 31339638579237) (lf 1135017065582231619) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412365) (lf 9297978767246163886132) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712081641) (lf 8707655911099364409352) (lf 16712081641) (lf 16712081641))) (node (node (lf 5972860937) (lf 3424597) (lf 9076734941847163109446) (lf 5972860937)) (node (lf 3825655861) (lf 105564659515436) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215052822) (lf 9298276029010826690656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129722695761) (lf 8560081960708442816524) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745419399) (lf 11677491246) (lf 11745419399) (lf 11745419399)) (node (lf 1564735) (lf 131955086458956) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 792718756635082774) (lf 1827037) (lf 1827037)) (node (lf 9298276040562678857908) (lf 9003056021156922195982) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 10134560903) (lf 8389533793) (lf 9002902903167637831702) (lf 10134560903)) (node (lf 97318524477583) (lf 954858784151855150) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564270217) (lf 6715398563727063498796) (lf 14564270217) (lf 14564270217)) (node (lf 7852564517) (lf 1108015261108060268) (lf 7852564517) (lf 7852564517))) (node (node (lf 5570207763) (lf 3457327) (lf 9076734924254977064998) (lf 5570207763)) (node (lf 134702859493557) (lf 1080980466318344259) (lf 134702859493557) (lf 134702859493557)) (node (lf 131955422757064) (lf 9298077847537477845046) (lf 131955422757064) (lf 131955422757064)) (node (lf 68727060930637) (lf 7969930263337716285448) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10478164998020038606860) (lf 3318163) (lf 9076843033735778336848) (lf 10478164998020038606860)) (node (lf 12953526453) (lf 116559910174766) (lf 12953526453) (lf 12953526453)) (node (lf 135804653068439) (lf 1062934733338279944) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507057856689) (lf 9003074034455920082956) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15637733513) (lf 14362632278) (lf 15637733513) (lf 15637733513)) (node (lf 12953575609) (lf 136353804124246) (lf 12953575609) (lf 12953575609)) (node (lf 6241820749) (lf 936838887815544859) (lf 6241820749) (lf 6241820749)) (node (lf 136905775308983) (lf 7674593213570546450452) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 109960357789828) (lf 3449251) (lf 9076861016248450646038) (lf 109960357789828)) (node (lf 62125695688749) (lf 1116991671687995444) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249124504285802504266) (lf 9298059827641410191404) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7986864231) (lf 8707502788712033533960) (lf 7986864231) (lf 7986864231))) (node (node (lf 46732801187861) (lf 3309881) (lf 9076689893756261417008) (lf 46732801187861)) (node (lf 31339772698647) (lf 1135043453861691459) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544200349672429731860) (lf 9150539929242110165056) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 139104127590605) (lf 6051171644292049518604) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1835164) (lf 3506539) (lf 9076897090125446414440) (lf 1835164)) (node (lf 1548467) (lf 138550545711156) (lf 1548467) (lf 1548467)) (node (lf 53332287332425) (lf 1071941932861472780) (lf 53332287332425) (lf 53332287332425)) (node (lf 16309182643) (lf 8707538820807587446798) (lf 16309182643) (lf 16309182643))) (node (node (lf 1044936280432214152) (lf 819744752848519196) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14295867525) (lf 7822284264148849655836) (lf 14295867525) (lf 14295867525)) (node (lf 1826911) (lf 1071947981182058534) (lf 1826911) (lf 1826911)) (node (lf 8121131113) (lf 8707754996888236507156) (lf 8121131113) (lf 8121131113)))))) (node (node (node (node (node (lf 548869) (lf 8121032793) (lf 8707800032884510294036) (lf 548869)) (node (lf 15772000427) (lf 918820090991370268) (lf 15772000427) (lf 15772000427)) (node (lf 125358554316932) (lf 8855392004271011168284) (lf 125358554316932) (lf 125358554316932)) (node (lf 6376054815) (lf 936845489918836784) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476770955) (lf 3178761) (lf 7969741127546529169444) (lf 11476770955)) (node (lf 1369155863667154990) (lf 963870386754863158) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 15906480331) (lf 1116987273641574444) (lf 15906480331) (lf 15906480331)) (node (lf 6912794663) (lf 6789068426640514777096) (lf 6912794663) (lf 6912794663))) (node (node (lf 954848892909928580) (lf 3506491) (lf 9076734929752535203888) (lf 954848892909928580)) (node (lf 65424633159703) (lf 100066027552796) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368595) (lf 9298167925027583557696) (lf 14564368595) (lf 14564368595)) (node (lf 9298240007368016167084) (lf 9002650696090946486284) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 303139) (lf 3277173) (lf 303139) (lf 303139)) (node (lf 1564827) (lf 116560447045686) (lf 1564827) (lf 1564827)) (node (lf 6510288969) (lf 738668406630473742) (lf 6510288969) (lf 6510288969)) (node (lf 66528305913909) (lf 6789140487533087719438) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1409359877) (lf 1121531563521933496) (lf 7674584207470803320854) (lf 1409359877)) (node (lf 130304007577771) (lf 109962102112286) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 1080963973643681822) (lf 1646665) (lf 1646665)) (node (lf 15101272273) (lf 1107986673805738040) (lf 15101272273) (lf 15101272273))) (node (node (lf 112711552835723) (lf 3375389) (lf 9002839860469435924516) (lf 112711552835723)) (node (lf 7717953587) (lf 1116998271643877440) (lf 7717953587) (lf 7717953587)) (node (lf 43435743043599) (lf 7896107279136445759534) (lf 43435743043599) (lf 43435743043599)) (node (lf 13282196222757368004680) (lf 7674584199774221926408) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 117659959222418) (lf 3457357) (lf 8560262128882793775160) (lf 117659959222418)) (node (lf 135802505322663) (lf 13690830878) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106587207) (lf 9150666036628746534988) (lf 48934106587207) (lf 48934106587207)) (node (lf 16040911023) (lf 8560027917512914272268) (lf 16040911023) (lf 16040911023))) (node (node (lf 15369347237) (lf 3178881) (lf 15369347237) (lf 15369347237)) (node (lf 12953559221) (lf 13422411848) (lf 12953559221) (lf 12953559221)) (node (lf 1117012018962530504) (lf 747682760227078164) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 136905641205941) (lf 9002839848374808018958) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1006706695) (lf 1139544861982818492) (lf 7305739397988488773654) (lf 1006706695)) (node (lf 61026184060967) (lf 1008900880973979692) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512009) (lf 1117004865827602462) (lf 13490512009) (lf 13490512009)) (node (lf 1892515) (lf 1062968269717995608) (lf 1892515) (lf 1892515))) (node (node (lf 9961593105863866925062) (lf 3309861) (lf 8781623046772594769956) (lf 9961593105863866925062)) (node (lf 31339638464533) (lf 1008918473160097859) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 9150666023434607001652) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449976939) (lf 7674674271766769500168) (lf 7449976939) (lf 7449976939))) (node (node (lf 1261056277933637640) (lf 3424599) (lf 8707908146763358076998) (lf 1261056277933637640)) (node (lf 4362543157) (lf 117659287601196) (lf 4362543157) (lf 4362543157)) (node (lf 122610110881991) (lf 698136016694919176) (lf 122610110881991) (lf 122610110881991)) (node (lf 7584161873) (lf 8560117989505461846028) (lf 7584161873) (lf 7584161873))) (node (node (lf 100617059360903) (lf 12885450816) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309023) (lf 15033172046) (lf 4228309023) (lf 4228309023)) (node (lf 1827019) (lf 972862741730230294) (lf 1827019) (lf 1827019)) (node (lf 13798705064518622167094) (lf 7674521155976508391444) (lf 13798705064518622167094) (lf 13798705064518622167094)))) (node (node (node (lf 13355835527) (lf 8120967233) (lf 9002947939163911618582) (lf 13355835527)) (node (lf 131404458746023) (lf 819754099167117364) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906121) (lf 9297969755648862617644) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 5534653800828964536328) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013723795) (lf 3309873) (lf 9076861025044543668262) (lf 12013723795)) (node (lf 134702859460757) (lf 1117010363385823299) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 9150666024534118629430) (lf 5839167571) (lf 5839167571)) (node (lf 132507057873101) (lf 8560262102494514708488) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14832345229) (lf 3490145) (lf 8707908156658962727000) (lf 14832345229)) (node (lf 516157) (lf 138550143057966) (lf 516157) (lf 516157)) (node (lf 9076770979996205891734) (lf 698139315498287116) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8892402629997261095088) (lf 7969660050658608447502) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15637880997) (lf 16107462768) (lf 15637880997) (lf 15637880997)) (node (lf 869299194305118384) (lf 136355548954736) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8389369885) (lf 1062939682415673380) (lf 8389369885) (lf 8389369885)) (node (lf 16577650871) (lf 7674638249566820237332) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1138821) (lf 113643491687329514818043960) (lf 8707836061681529323540) (lf 1138821)) (node (lf 1417261) (lf 963856087936163868) (lf 1417261) (lf 1417261)) (node (lf 56630687948871) (lf 963864884028997662) (lf 56630687948871) (lf 56630687948871)) (node (lf 1827031) (lf 1071953478740197424) (lf 1827031) (lf 1827031))) (node (node (lf 7453250302387237781643) (lf 3326217) (lf 7674638258362913259556) (lf 7453250302387237781643)) (node (lf 132503030849709) (lf 1080963973643788342) (lf 132503030849709) (lf 132503030849709)) (node (lf 15906513101) (lf 9150666019036560490540) (lf 15906513101) (lf 15906513101)) (node (lf 15638257831) (lf 8559955857719852957704) (lf 15638257831) (lf 15638257831))) (node (node (lf 954862087519248516) (lf 3440961) (lf 8707908134668730171440) (lf 954862087519248516)) (node (lf 93696104730989123407757334) (lf 10469621788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319253) (lf 1080973869248528456) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298240007367613317292) (lf 7969660049559096819724) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1351843) (lf 3309943) (lf 1351843) (lf 1351843)) (node (lf 855787295240175770) (lf 136351656640566) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709622509781) (lf 792718756098211854) (lf 123709622509781) (lf 123709622509781)) (node (lf 112434676557187077582389300) (lf 8560027918612425900046) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 2483200005) (lf 1121530463204868280) (lf 9002749780780306956310) (lf 2483200005)) (node (lf 130303739076749) (lf 116553870237726) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745223) (lf 1116998268757737502) (lf 57730333745223) (lf 57730333745223)) (node (lf 942181) (lf 1044943973456347206) (lf 942181) (lf 942181))) (node (node (lf 112711552966797) (lf 3490077) (lf 8560181053094384680996) (lf 112711552966797)) (node (lf 12148170899) (lf 918844280247222339) (lf 12148170899) (lf 12148170899)) (node (lf 100948774286038799349235726) (lf 9298077843139431333934) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145191) (lf 8707610875103090622472) (lf 16175145191) (lf 16175145191))) (node (node (lf 1543675913) (lf 3457359) (lf 9076843020541638803512) (lf 1543675913)) (node (lf 9076653869361651925158) (lf 15033171998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 1117024657037197390) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856946225) (lf 7305658327697637818380) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1368103) (lf 10940022812) (lf 1368103) (lf 1368103)) (node (lf 12685058221) (lf 131954818023496) (lf 12685058221) (lf 12685058221)) (node (lf 761939) (lf 936833944576983060) (lf 761939) (lf 761939)) (node (lf 139104664330421) (lf 9002902898769591320590) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1543626759) (lf 16510730430) (lf 8707691947592964833302) (lf 1543626759)) (node (lf 61026049777679) (lf 1116987273641484332) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906183) (lf 1117009263874179102) (lf 128107668906183) (lf 128107668906183)) (node (lf 1089999768121016482) (lf 1062977065811017832) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 95667109314694) (lf 3260711) (lf 9003056033251550101540) (lf 95667109314694)) (node (lf 93089501971846011145191444) (lf 116553870327875) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716473473078771788) (lf 7896071254737473241142) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 15906726091) (lf 9076626821371245559816) (lf 15906726091) (lf 15906726091))) (node (node (lf 253979) (lf 3277145) (lf 9076897071433748742214) (lf 253979)) (node (lf 11511308769138242404404) (lf 138550008840236) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 119311441649815) (lf 747682759421771784) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107241) (lf 8707754992490189996044) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11208532105) (lf 13690830883) (lf 11208532105) (lf 11208532105)) (node (lf 1581247) (lf 117661971955796) (lf 1581247) (lf 1581247)) (node (lf 1663131) (lf 1071941933532561430) (lf 1663131) (lf 1663131)) (node (lf 136905775538391) (lf 6493992585651732906004) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 7305658333200028598407) (lf 1729448235124916288) (lf 8781623039076013375510) (lf 7305658333200028598407)) (node (lf 8781505959783715651750) (lf 918833285130903604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7181295691) (lf 8855301941074556616748) (lf 7181295691) (lf 7181295691)) (node (lf 16443547813) (lf 7969624018563054534664) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 3506485) (lf 8707691961886615994416) (lf 1220629)) (node (lf 9002857885867424759956) (lf 1117015860944044099) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 8855355995265201438784) (lf 16309215443) (lf 16309215443)) (node (lf 130307900154029) (lf 8707908112678497615880) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10551816850382935736334) (lf 3309923) (lf 9003074076237361938520) (lf 10551816850382935736334)) (node (lf 516147) (lf 112162266251316) (lf 516147) (lf 516147)) (node (lf 66526426882133) (lf 792718755963994124) (lf 66526426882133) (lf 66526426882133)) (node (lf 1990771) (lf 6051207674188580175886) (lf 1990771) (lf 1990771))) (node (node (lf 15637815433) (lf 16912769148) (lf 15637815433) (lf 15637815433)) (node (lf 14295867593) (lf 6641602571436743295004) (lf 14295867593) (lf 14295867593)) (node (lf 15101304989) (lf 792724804284579878) (lf 15101304989) (lf 15101304989)) (node (lf 66528440393833) (lf 7674674278363839266836) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 1204359) (lf 136905775456473) (lf 9003056024455457079316) (lf 1204359)) (node (lf 26941055082509) (lf 1116978477548462108) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 900818886352863262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510288977) (lf 891813889544077368) (lf 6510288977) (lf 6510288977))) (node (node (lf 24740957888517) (lf 3244301) (lf 8781442902787499622436) (lf 24740957888517)) (node (lf 12953460909) (lf 900825483422752832) (lf 12953460909) (lf 12953460909)) (node (lf 14832738445) (lf 7379517380278345973806) (lf 14832738445) (lf 14832738445)) (node (lf 16577781959) (lf 6789077433839769534472) (lf 16577781959) (lf 16577781959))) (node (node (lf 3691241495) (lf 3227975) (lf 7969885253729721565240) (lf 3691241495)) (node (lf 135802505339063) (lf 136349911810076) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443449557) (lf 8265105225299742343240) (lf 16443449557) (lf 16443449557)) (node (lf 13503521126143666995246) (lf 6789077436038792790028) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1351717) (lf 3187075) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 12885540928) (lf 4362575901) (lf 4362575901)) (node (lf 136904298930391) (lf 972862741193359374) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641320629) (lf 9076536752677232869390) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1122437) (lf 8389566557) (lf 7305703369191469744150) (lf 1122437)) (node (lf 8707709976289488486540) (lf 136347495456798) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852041) (lf 954873077803057182) (lf 48933703852041) (lf 48933703852041)) (node (lf 876611) (lf 1107994370387132486) (lf 876611) (lf 876611))) (node (node (lf 918828892453707914) (lf 3440927) (lf 7969930278730879074340) (lf 918828892453707914)) (node (lf 16308920467) (lf 963880277192015939) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644899552838074382) (lf 9298276001523035996206) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136904835899593) (lf 7674638242969750470664) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5972877321) (lf 3293521) (lf 8560226107782356140102) (lf 5972877321)) (node (lf 9076653868811560468630) (lf 95669054717996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103366625961301253300994070) (lf 9150593984532266614870) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584210993) (lf 6789194529629104635916) (lf 7584210993) (lf 7584210993))) (node (node (lf 10847144912192639614982) (lf 11544059948) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16980091053) (lf 116561923440716) (lf 16980091053) (lf 16980091053)) (node (lf 1007711) (lf 1098963531162615828) (lf 1007711) (lf 1007711)) (node (lf 9298276040563618382004) (lf 8707836058382994440206) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 4764917767) (lf 8389599345) (lf 7969885235038023893014) (lf 4764917767)) (node (lf 91277957943850287122169870) (lf 900815587818102830) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638077641) (lf 1135039055815114782) (lf 15638077641) (lf 15638077641)) (node (lf 7047258149) (lf 1071986464089030764) (lf 7047258149) (lf 7047258149))) (node (node (lf 1204243) (lf 3391789) (lf 7674737338654227218470) (lf 1204243)) (node (lf 101716973740181) (lf 138546787237955) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353741) (lf 9150485880549023481910) (lf 132506252353741) (lf 132506252353741)) (node (lf 15772246187) (lf 8707754990291166740488) (lf 15772246187) (lf 15772246187))) (node (node (lf 1286173) (lf 3473755) (lf 8707908152260916215888) (lf 1286173)) (node (lf 12953526455) (lf 109962840309806) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164759) (lf 936833943771676680) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192074417) (lf 9076770938758344933388) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15637815463) (lf 639043) (lf 15637815463) (lf 15637815463)) (node (lf 1581121) (lf 138552693194836) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 792723704772952100) (lf 6510321741) (lf 6510321741)) (node (lf 16712130743) (lf 8560027921910960783380) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1188989884648439812) (lf 3219847) (lf 8781695096670051434518) (lf 1188989884648439812)) (node (lf 8781505959233624260750) (lf 1080962877555081268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128656552321162) (lf 900814488709169196) (lf 128656552321162) (lf 128656552321162)) (node (lf 7986815079) (lf 5534662808028219293704) (lf 7986815079) (lf 7986815079))) (node (node (lf 3557007381) (lf 3506487) (lf 8707755012281399296048) (lf 3557007381)) (node (lf 1499191) (lf 1135039058432458864) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1116998268757852224) (lf 1744981) (lf 1744981)) (node (lf 139104396091597) (lf 9003074032256896827400) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 86441664369572064459407374) (lf 3260777) (lf 8781713156148537688168) (lf 86441664369572064459407374)) (node (lf 1007667) (lf 123157382692916) (lf 1007667) (lf 1007667)) (node (lf 66526426882121) (lf 972862741059141644) (lf 66526426882121) (lf 66526426882121)) (node (lf 16443662515) (lf 7305586271203111387150) (lf 16443662515) (lf 16443662515))) (node (node (lf 1044931881714614408) (lf 783712101566103580) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14295834757) (lf 9297969746852769595420) (lf 14295834757) (lf 14295834757)) (node (lf 16980353229) (lf 972868789379727398) (lf 16980353229) (lf 16980353229)) (node (lf 8121147449) (lf 7674737328758622568468) (lf 8121147449) (lf 8121147449))))) (node (node (node (node (lf 1335443) (lf 136905641238713) (lf 6125057705276382412822) (lf 1335443)) (node (lf 59926403915789) (lf 98966985670686) (lf 59926403915789) (lf 59926403915789)) (node (lf 117661167575174) (lf 864791188308672542) (lf 117661167575174) (lf 117661167575174)) (node (lf 15101321425) (lf 1044936279022436408) (lf 15101321425) (lf 15101321425))) (node (node (lf 9887797121270128132100) (lf 3424531) (lf 7674674287159932289060) (lf 9887797121270128132100)) (node (lf 1080969475564880044) (lf 963875879145463872) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232238784583) (lf 9297978763947629002798) (lf 52232238784583) (lf 52232238784583)) (node (lf 66528037642313) (lf 8559964864919107715080) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 47832446984211) (lf 3457353) (lf 8560226100085774745656) (lf 47832446984211)) (node (lf 100617327796375) (lf 12080021534) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803989) (lf 9298239987019668127816) (lf 14832803989) (lf 14832803989)) (node (lf 16175194343) (lf 6789140486433576091660) (lf 16175194343) (lf 16175194343))) (node (node (lf 10773348927598900822020) (lf 3416479) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8389107765) (lf 131954281152576) (lf 8389107765) (lf 8389107765)) (node (lf 136903762026697) (lf 1098963530759962638) (lf 136903762026697) (lf 136903762026697)) (node (lf 139104933028069) (lf 7969786151448175050766) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 11074183301) (lf 139104597410012) (lf 8707655918795945803798) (lf 11074183301)) (node (lf 26941189349415) (lf 900814494413422636) (lf 26941189349415) (lf 26941189349415)) (node (lf 12101532535098593320968) (lf 1135017065582231582) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1990885) (lf 1071971070926241872) (lf 1990885) (lf 1990885))) (node (node (lf 43432789794827) (lf 3178789) (lf 9002947946860493013028) (lf 43432789794827)) (node (lf 31339638579221) (lf 112161125417036) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434573) (lf 7822284277342989189172) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175145161) (lf 8781442887394336833544) (lf 16175145161) (lf 16175145161))) (node (node (lf 5973155861) (lf 3490133) (lf 8560262136579375169606) (lf 5973155861)) (node (lf 66524279136309) (lf 109962706092076) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038389123694614) (lf 9298276037806919712880) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129722695729) (lf 8707655913298387664908) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15503581351) (lf 12080930868) (lf 15503581351) (lf 15503581351)) (node (lf 4362592311) (lf 136353133035596) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 828747553654112278) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 9076861011850404134926) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208302727) (lf 8389533761) (lf 9076689879462610255894) (lf 11208302727)) (node (lf 131403519221927) (lf 1008901980485607470) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638012041) (lf 7895990184446622285868) (lf 15638012041) (lf 15638012041)) (node (lf 15906709733) (lf 1108015258960576620) (lf 15906709733) (lf 15906709733))) (node (node (lf 82814444134824463330082835) (lf 3506479) (lf 8707836071577133973542) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 1117009263874179139) (lf 101716973625493) (lf 101716973625493)) (node (lf 131956429430988) (lf 963870381587415094) (lf 131956429430988) (lf 131956429430988)) (node (lf 68727060930605) (lf 8560226073697495678984) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 85837127663780156267462668) (lf 3375457) (lf 8781713142954398154832) (lf 85837127663780156267462668)) (node (lf 136902151184565) (lf 117659421818926) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804116066455) (lf 1071941932593037320) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057660081) (lf 9076861010750892507148) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416589989) (lf 14362001475) (lf 12416589989) (lf 12416589989)) (node (lf 12953575601) (lf 138552827412566) (lf 12953575601) (lf 12953575601)) (node (lf 8389369941) (lf 936838892849070116) (lf 8389369941) (lf 8389369941)) (node (lf 16577880279) (lf 7969741118750436147220) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1138699) (lf 3482023) (lf 6494001601647080685604) (lf 1138699)) (node (lf 62126769446959) (lf 864791188510081078) (lf 62126769446959) (lf 62126769446959)) (node (lf 12249052440094493458444) (lf 8265060173910305767468) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7449927751) (lf 9002650693891923230728) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516339626131) (lf 3359035) (lf 7969930285327948841008) (lf 99516339626131)) (node (lf 65424767508519) (lf 10469228572) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 9298113881832055013440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104127590573) (lf 7305550241306580729868) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15033958556) (lf 3162479) (lf 9076870070726705397868) (lf 15033958556)) (node (lf 1548459) (lf 105565330604086) (lf 1548459) (lf 1548459)) (node (lf 66526963769429) (lf 1098963530625744908) (lf 66526963769429) (lf 66526963769429)) (node (lf 1108019665060905138) (lf 9002686725987477143566) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1400875) (lf 819740898585133084) (lf 1400875) (lf 1400875)) (node (lf 125358554317000) (lf 8855301932278463594524) (lf 125358554317000) (lf 125358554317000)) (node (lf 6510338135) (lf 1098969578946330662) (lf 6510338135) (lf 6510338135)) (node (lf 8121131097) (lf 9002902902068126203924) (lf 8121131097) (lf 8121131097)))))))
set_option maxRecDepth 524288 in
private def p40132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62486b931f03d6423c122873f25ce06d298fd0d7210a409c84f82fd263e4b62992c5330ee21f22991c8070d4d4c8648d895d12f2201c350531f8e764b9e97388d2a63b0034336931b8a2e101298cc13d1fa54c5e0b09315801a005c989c519020d4c463fe90bea61f0c74986c551024d4c2e34887fd259242fa984c11b082d4c1e09a9026a60b003400b851b05c6042a981c7e90d224902980c95d11a14bfe48d92f90d414bf63f990c0a5f7194c353454b8a9615142e852f992ba25e2003d26712e10016034908500d642ac34380631f1600040028007048a06d44698909123a105c292852b024e0c7486052f7804e3f4c07092e30046377c0b081070a1a147c1f780b3011217442ae92b0a5eb091c0da52f38c921eca2b4c7250c9d159e2b385c50ad14bc603691d0a5df13ac2b252ed8ee619b432752eb8cda145c93752e9860e4b62973c90912f61a8a972c80d1006427c17190bea5c700a40128f22a5c31a0c2998416a5bf257444643358d2e0184211433386660e0c19a52dd809e02040055257830e495a96dc7b305621c3a96cc18925954b5e06292d5919a4b4e4c5889ca5a3153c21152cf8022003409152cd801a0492965c67b00aa06da964c773102a1fa2963c06708410bd63ea87d7024d0bc617a837d05e14b162a6841ca587115c960c6630d854afe2de812b87a62142093c12b002e049a3dec7d7243d1ede07081048e1f1ef431f87b68e171c3c31e870aa57b0dec42948d99306236267fc7850f0e33fa95dc6790d4d4ae633881aca56f14342e843178ee61ed2189c31706260e3a95ac671035a03fc0818021014a101a959c3d106594ac60708124a55f20247da52ad921225ea955c6692359435e33c867b21ad06760c3802d043e0672954c0e102154a9e04280caa20b021405a51038ee61ee2396d103220a1cb488052a583224a8e34c81c8a47f0f3491f48f5932a23d2950c15502a202ca276c4ed0efd4a7e04280cca53b064c1028020a4ef013493b529b85fe06da94cc687082b0fa420a529780fe033a94ac8c5130f26044c35293855a0e3a948c381071a08c2947c041020d4a360c886950c9d4a2e0698886a4e710b4939528987021742943c24516b54a169428b7d0f062dca942c7850f0e2f5a460c07711822664444528393162392940c6a524ff06d493ec0d312e124de4ae8936a4f7265c4705273a4d649cc03b5279a4ce24ca93bc3e9082a49d603b891524e7265c4435271840609b249ec995127949be22e926d806e1012935c3e90312232448a81b70f82105a934c45b0d85264e020840490fb21f44c9441387d2104a933c997122949960c3819ca4c7017403e526184da1ca292fc897118549763948203071d496e113838ea4b31dd42e85257858e195c017819ea4ab1ebc42140bb81c2041a05bc0b7001e02ea929c60f0fce2142928c84f063609d2927c14f078e045c0b9524d829e0f240618174a4970f3c924c7cd10a1491e3d587990c9d49161e7860d10a21a441d685ed248721143669234a483183491e523f84060a34139523d879e214a91dc539247346e445b52378bee211291ac843108a1dcc333864ea4670a543b2410982120044087523180821002917c01b002e033243bc00b10ee21d2916c6d308ed48a60359228a4571f3442885c50efd22964ca88a4a453157c8e4522787aa2152912c66307fd488e39a86750d51488632b819ca43f0f4c427521d8a9a108a28ec50b0a3a174290dc6750e621aa290cc3ab02f9485e3e4862f0d4d4856092801b0199484e0c185ef02f5484615a838ea41f17c424d520d855a0cba905c0410215482602092078a42042a902c54f0849480e4cb8970a40305442e851ff81c204a28fec18f008600828fdc4eb0ba147e6334849507fd47de22291e6a3eb19a424a840692ff265c4bf51f38aaa17426cecd9d0ba147c63388043080547be091801b019547b64cc88c0a3d70aec1b251e98a9e112420f444b8896479e3468420a3cb153c2248422a3c7038c1c751e1807e0ba4085408f82aa023a4a7c981129d477e34d826ea3bb069401051db803604b28e5c3cd07cd22ce8e588b2a3b312bc8ebc87f11714756066801b0245474e0e486950d3221528e8c69b0841473e0c881c8a39b038409151cb934a257a8e4c6970849471e34d8424a38b064434d81c8912f262c44b492b934a24aa8e1c7730f6547064c589a8a37f17b41d98844a37b257c4a1c9a5128546ee454896090ff21fc49748d7933e235a8dcc87d128d252e4a5896911ed46de14883e6a36b23b44ca88aaa3670d8c360882ca363055406651af84fe2d5a8d6c6cd0e0d46ae101826e93431a2c361470184061c040d38232910322044d04337866e0e2413b51a9832606541c751a7840608da8c9d193175d46961bf826ea3470efc8c751a1921a22a64cf88a8a33f068c1d7823091d7267c47549cb939600828cec4e70a71466e349919980d610828cbc203075e0e3a8cac14d0bce056a8c9c281167d46465d380c31649221644289430a71463e151830a92d719b42024911917e034e4cb88c881a3034400a80d29107220c488487390e625ac31c48dd9306237246dc9a511b546360708020a31713ac291499d933e26728c4c90b230f269445948bb92d222ea457c3af0465220644088aea30b053c30183c302e5460e36c838d0ba1) (ReplayFast.packedGroup 6 0x1dc447888d1212257448e89ab11a223f447384170a4a1e2484281b526da49a23c4d369032219440eb908f26e242fc934872b26ae4d8c11e8801039221b417b8789069d300e8fb90bb0cb242fc328862b1bbe42ac026933f0c8a1a3c345908521824cec497845b0a2e1b2403b8405244a1ecc3dc8fd3110e00f42fb83b3132e05ac9358c0301f2344a99fc04d2176196485f86310c564e0485b936f111e242448e932721821dcc99f536f80ee050409b813d00464b8c84f90271fa6058417187b6a67f18c4315888f111a24244ae891d11a2105c99f85250a5a4dbc8425381809a24bc22d851700ee223c484891d082e14942d3537f902e2064996537d921226424b6c99912da18e292dc12f204d20f63828709107a496a954c04125514dee29082e30f714de609b90b68a6342e48fb8530a5374db411e868d03da423c123935f21791f0e342929a8f1f1b3438446c5888a1b0a298c531217242ac3c790850d8a1f0c85b933b10324caa9b6c74f0eba4db485e535f8d9a1ca23e1c04d125e205c41180772182427c44682ff12ba1c5646893328d8b42ac32f86c500464b8c49790b726761264201813725ee409a362c687031201341f4807724ee2224447888d133224244ae896d123a234420b9333036a08f49af90c10f8618e43628715217a4dde3a786890e514d7e3438189036a08f41f49376a68724bc9a753378a4a261617b81288f1f14c485c935f26d24d3c3478191268642ac02683e90cbe24bc40b881d00ee430485f8889111e22343418771133224244ae8985123a264447392e1082e409c29287c705ee07240eb86bd047a423c1ec8283050e083c39b90bd0d9a1c1c419878f025a0b2c99b535fa1724da49a790b90d1e064429890ab009a197c4978077111a2574473935f05ee07240eb823d211e4d8c934537387b20a0a9b1c72b26954d7e855804d125e01dc4478909123a4d0c1f4935f26e6116c66b535987aa214a9abc75d26b14d0e855865f26ae427c0ed908526c6008c01392e3125e3f4c85b8499080e14849a153638d0e06240269363036a08f43f583e900ee49dc444888f110e2664484899712da247493590c126ef1a2c99f86490ede18e438a90bd26eb1d3c3945363809a0fa446988c91212265c48e8887082e01dc2bd892f216d4d5e3f5804d101642dc4978077111e2234443890912ba265c48e88d126c64214343926b21821a2c9ab933ea6c7202c85b936326e604d409d90271fa615448ff537386564c1a9b8c773026a4dbe3f4832b204d14c685c91f70a614db6123908ea6d71a346ef8077026e04f401192e3204e3f4c2228663080a100c21184eb0a3e12242ad85d09327198c4c9536983b6427a9b3c8a911694d96105838ea6c31a342228422a6a34d149a7c141216d4d1e0c48685060e06da9a2c68d265f113c21052978ede1dc485f881d0cc21ee2298d0bb217242ac1f4804d265e24bc03b888f111a24244ae891d11a24a5c17b9333210a14c484f831b0632430497090268a6342e429893068d9301043644531809a24bc03b888d12ba234494b82f72666421429888e726a24d8a999c1890d0e06da94bc5310fd601344978077111a257447388d1111e242448e8889133221d41f49333204e4b84860934f210a06243439347036e105c0da908f023e08f4122800b252e3e2a999d361213e4ccc9a25361a6c24d8e3fb90c0a6c31fac34585510fd24d5e3b98801217d14c6026892f00ee223c484891d07d214c4842935726bf430434192e1082e409c9aec52503b6427c9adc13b25623f4a9acc3d9211d4d5e026892f00ee22344ae88e70a6242149a89027269e0c6c09a909ea6ab16ec4a99353933e258430c534f8d1e06440e481d703b608f4847934f213d4d46347819103b60cac84f81c903ae08f4847934f8e864d2e1ec82868a6301344978077111a2574468888f121224741f481890d0e14c486092e1036e409c17b9332925f008c013892ea6671a1c1f4888f1212247420b8de18a4a049a298c6870312013440b934b204e3774446853112ba0bdc46881b69bbb01dc0978023125f3f4c28c86630d93116c20245318d161a1c0c483e91bc23774444888f111a4ccc9a3899912122574395908f12da261448e89ab11a24a6420b933f036e06d4298876f0ee60c0c1828245047e091c31c90bf0d9212cc497883513061e3c436890507260de29a5c55126964d3618e8126a6971a1c0c4804d213e4d2c17b81b71192265c44380770276008c9718fd302c2146405d534ba13e154409d8129266f03847e9532fa16e4cdc405909f265e4d160ed9084a65f42dc99d9345265d4d260f6908ea68f1a2c343818907d22224447888d26662664484895d0eae25b448e88d1217a4cfc363876f0c714d16405909f063a4ce29a1c7ff217d4ce609e9338a68309140da533f87d2062434381b7082e0bdc29287e8a66f42ec9969331210a4cdc99d533d847a0352999c68703120fa4444888f111a2664484895d12da24744688417036a149411e93330fd14cee8558687031242dc02690c1264e246c4ae88d1036e0bdc183813d204e4ce68e68fd2a66f20645d886bf03da2f9c3a1908ea66b246c98081b4a66719243b787290c721b1c85e533183b64cb2997c137204d4cb685b932b8282427a994c161007202ea993c3e90d0614ac20b50d7a10a)) (q (ReplayFast.packedGroup 6 0x14441fe84771805022e6ef8403080a17c42838c03090e42ec397808a862b423c75393a721720014213866303b6421434386c30e5624bc026808b002200f479183151f1609149a0808126e2232c1eb899903062254092817b0b1e055c912847901390c560098011001e4214343872b211e4b3c987812505ee0c5486085252666234c4648909132e264447080d5047a0a1410d90bb0e9e09bc105864f0ede1f2a045c687009a377c20184050be2141c6018489090e3c8c85d821b01163e2c122934123df49ec142408ba3de23244cb88e101164ea606a823d0509300e2a58c030ba147be343818923dd4e9e85c86c924b7496c7e95349a1564d249d2c005084e42dc218939d1d4d4dc60c49370a7470f5c0c15349a15642e49a493a103de3a9a9d0d09f21721b249cc539f8a2e169a364c6630d914d8e9cc909ea69342e4331934927363a9c842909f211e1a1c02c8189000a109c85c93a11f1609140da88c9119a265c4c588e1113a4d8c3618689217a12ac0638081273d487602c921ca7434d249cd8ea7000a109c03e800f01994e7e9b58f22a73b00dc03e539b80e207ca9ccc13b1fa54d269cc9349216d4e6600290b908624e629a4d0b90cc64d229ccc1dd1d4d4d2685c909f03ba3a9c09d8fd30d93146436448ff934a23fc1bc4ddda04e1b1684f807b826a3a9a002d0b900f6001436280671f160184753806b204e01b4842804526f24d24227868d1bba22344ae88d126821a1496290c08d8b0184753806b0c65196634686c4800b01ec85c865903e20012640c83519014d3e28c926e800b42e403d90ab269e42143438ea70cb24e649a480631f1601149a088c9132e221c03b892f000a42da9a0c18926814e667539027026e42dc497934f21564214022939780ee1a1c1f4888f111a24244ae891d11a2105c08d9332a6ff02bc083534f83b619668558045213e196402e805f204e4d3c9bf9085204e205c99790c0a69f427c02e902726fe119c02f9085213e017481382fd00b63e2c0f7908f17022ec4122834b16ae2db415692b28cb3427c8558ea70cb24d3a9c1c52d2705196684f80450c6601a48428687031224bc03b8659111a43044ae855111a24ccc9cac2f7024d4e4e32f86cd0e9e1c229c8c67f095610529c7c6490e514e0e1f49382a71b0ecc17553838d0e4e0c9c5c2fd2665099e17b91cc80f7099c75390b900f64e16346845308414df63e4937d11a501ee1338ea7217201ec0f886c12156427c9c290b7027e4e267e99387806601f29abc05926ad4e163f58817103a430485f86830ee20774842805905fe1f0c469890913221f1a9bfc139216d4cc61d4823080f7099c75390b903e201ea38ac21b2175035e343805903120fa4040824525ba21ec43c8875121225744cc891d11a2226c20b81b90242031203dd0ab213e07740f79085211e0164343937f08ce01ec85b8139027e409c7e980e1270a27ac01093871e46035c7c59331239a1c5448d5387a11e42140b08085010e3e2c1228b6504da0f340bd53858d0e01641f483450af64ccc9c1d301082d4dfe84f8bb100fa0d141a6834b00664dfc5c0521da6661f0c17b921d21814b4e06392d3122d4e0631e872881af1a1c02c818907d2091404081b51196234c4cc890910ea247420b8525256204947e980d70056002a9bfcb6d17260ab41d382eaa6e306d4143927ba4f623229b6c37f04d94dae018807ca3b7476c065536985fa06da9b0c499080d4c3601e930ca6bb0d740bd5357a64e4c043e1c1890f854d460b080b2a68b1fb485f534382c205ea99fc68d267d145631185150b554cfe22792d0a677191c01051efa66606d417b823d23dd4cc61f484170a4a4852997c3e9060e4b849999301a602246a996c65f007a1114986c49908054bde195930c892f125c24485d08d8b198c362529b8aa6174290ec55102511c564ae82f70e29300e30e85a88f8b1a2c227921c8c674c1c84f453182c200e40594327875a2102133d0b90a6218cc317862b064e1fac60190c104ce42140258659213e208c85b933b0d1a4dac4478909088a264421185250f89196602582ff036e23244cb8887268601da133d3690d1e099c855932f269d099e9a7804d0d1e064460190c10cb242ec19387eb0ca218c4317862b125e207403b888f111a24244ae891d1322239c20b92e10f8e149481382f70392075c11e908f07b20a1c39b90bd0d9a099c327922b056e04b2601d37f064d23f63e6864e8cb30c9c32c90bf103a207c9964789809a4c9a193c6330c56300c3c49345216e23f48608327210a012c9b5888d12ba23440db81b505fe4a6c84f526b8eee0e3a47ec62b18061e249a290b70c660c9c842804b26d622344ae88d1036a4a6c9b0909f0abe4c1a193d36926a21e22190c321064e0e3a3c4c6330c5642ac02687890d1e1a243459085217a430499d892f00ee22344ae88d1266606d417f82472692427a3c4d0ab0f1223f499d9331210923f6860804d180624bc03b888d12ba234447e908524d64ccc84782ff03da427a47ed0c1009a18c44978077111e242448e92e1204e18ac9ae84168f1342ac6018789216e4cc484288fd213e013432881ed211e49ac03b813700464b8c813849925ee100a935c6330c5622344ae88d1036a08f412390bd1a271d3c9af48fda69e1e260268c030ca218cc318862b125e) (q (ReplayFast.packedGroup 6 0x134045908f265e4cd60e990848b3342ac2cc930f00f54c2e0c49391049e4cd22ccd0ab00f6206c753804d000a19e41f4808b211e409c0e990850b3204bc7e98591217e195495d8971132e232448a930925b11666855807b204e206c7538005025e16647e9498fa616001203dd09f1d4e0134002867907d21a740fc93890a4a105c48d895d12f2263c03d90270aa201a486087fb02764aec7e9862f04ce1f229c4c0050d3a07e484f8ea71bba01a49ad536fa5c601da951c06903220cac9515361800a19e495d92fb0ca24d8485d53398cf606240db88d31212485e4bd8991242d022e9c48ea701164e84292936f2156001413c869d03ee01b409b902706324ce29d3c80700094dbe002843b07d219e40268417123624544ae899712f2221c9d2936f217d4e9632a8803257548263538655217e0b8c90443bb82ca0eea995d32b1d4d4e860028ea7011609e434e938903ee4c6409b902700d20c648ff539b8a5a105a9c4cea72656022e04590b6a5eb062497a537b80d6108a4a3c5bb128e26544aa53798fe600129b1c67b26814d4e4048004a6931d243545345a6a624ea902c6550ffa4aea2ccd3110b231dcc336937a82d31d24002408b9d4e001413c869d03ee07f404587eb103620841ad90c1217e1d2433b86550d4625c44bc899712ba24544468169215601b434d85910b3210822c8c443084505a6002867707d210cc026841725c214948138069025203849a28fd2811709e4002869d03ee022c813806902d2145634d920482d309e4002869d03fa022c81381f700d206447538ddf21560fa433c8433009a145494d85250b22105c48a8997110e4d147e980e1008202ec010807725c605a4044854aa5370c640934515809a0014219867907d20c640348191024e149420b8915132e221c9a28fd301c201346ef85150a964a6c01192e3011200829a2c04d000a10cc99fc02700ed4c1e98790c0811709e4002869d03ee022c036869b25f3110c21052ad92f225744468076821f01b48e3408b9d4e04bc7e9804904f2001434e81fd03ee42ac1f486790866022c28c8041255a14942ca8417122a265c443807725c60584087835d03094ab6002867907d209e42d286230c3a1d2495690c125c21fcc48d92f90d514ab6002869d1bbe1a6418d87e9259218fc3bc90bf080e17443fe848721761db441f90b9906a34fa045c005215610cc33c83e91132149420b891b12ba25e485c802325c6146491884050932194404590baa1730014855867907d210cc85c529b800a19e41f48433113242e62929275082d24be4438076913314642d3475d911e4ab43524715a55a223a045c73f0d49001685c808b0d1a0014213871511f23a9a38ad0b901161a34002842711321c5449783070eba430294bc55925354666446828512ba239a4d5c06b267d1c5685c808b0d1a00142138715216e04dc44cd199204d1c56497818900964a5c8608685036e234c4848991000a109c85c808b0d1a226438a806b204e04bc7e99305217e1dc43f689ab0f914a5e00284272172022c3468c03204e1d763ae9378980701ac2af84229357149420e475da172022c346875d000924be85c808b0d1a001421383152109226604590b90d1a0014213889911f3018421048e18a42101244ec4270841226684f8ea701161c5403593068ebb109c96247158116001421391e721710c560368420811742e438a8ea7011607c484f408b8e2a3a9c045875d216d022e04587151d4e017c842805d204e0bf48558687062a1fac02290b9102e207486090bf0a661dc43e4898d1302233c9c54715862a42ac00290b9086242dc41186c926c50c5685c83151d4e07c4855808b062a3a9c02f90850d0e016c7c5805d204e01141f490b9213e4e2c4698909123a1c54344868b217a4304255853308311d76045805d0272409a38ac75d0e2a423a3e5c3d702f51d7618a8ea703de42e238ad09f0116011485583151d4e0174813805f210a4e2c4698909135642e438a86610cbe42fc85d880107b21d0c41a886c8e2b022c18a8ea7008a42ac02f908500b63e2c1228687000a109c85c86c30e5618ce1ec9370862b022c022800d2156001421390b91bbe10c485b86630d92100c2028fd30be2141c31986730d1e1a2484290bd031204ec84f8315211e091c09781b5204e2334031898b1f16227425580c701023c8c2448c028c6742ac0028431216e022c00690b90cc6109c2028507080617c43648fd3008a377c361872b0c660c540ed908f210a1a1c097902700c63e2c12293411192265c47082851806122424387151e4518ce045800d217242ac0028663084e101420185f1086242dc3648fd3263a42fc84f82f1059618cc3ae90bb107e20d44008cca8c67022c9cd80690c65022e85580052172022c44c88230f95226685593a5213e022c85590b927423a9c44c81ef211d226685c881d217e205c86087eb000a109c47c8899210923e61ec805905fe1f0c464899711f20d3c16593889133077485c408ba156001485c934901161f2e85b843103e23a9a045c315011515164cb8898862b07b485c408ba17207c40028427211e3a9c85c8663062a1a3c8428689217a1b247e9868b218204bc813808b002219cc0268189048e06d446989091322190c3228ddf259e049417b85250a8a1f2c1a992970f724d143e447cb801e) (ReplayFast.packedGroup 6 0x4e4437932f1fa6427c32a90c10b2242fa1a7c08b069e07ac84788c910ea3f4a472c669261921d64728427011600dc931902701b205a4002808b2156239401b8427275a06bc0c4867907d201f402d8f8b048a435c0da90bb119619a498689991e4621d401592dc919305a4002908f011642ac4728037084e4eb40c486790d3a1464202863b0c7a19a485d873f0d4625c44cb88c9036a08f412390bd0eda1ca2472c08b069e4ce404588e5204e4eb40b48189000a42ac33c83e9257625c44cb88c9122a06d420b82450a4a3a9c7c548e5a75a05a400290ab10df062433c83e9257625c44cb88c9122a4c240db434f82d206bc045909f069e109c01b886f1fa604c490a486f811600dc9d680050a32101433490bb26f24c7a1a7c00502d2427c9d690ab01164da495d8fd312e204c44cb90271192017490e801108ba01f20b4c08b210a017c0b48427273905a684292f702d207260ec808a82d3022c7e990ab213e05a485b8139204e03849cc891b12ba25e49a7939b000905a684f808b03924d3c7e9934d000a42ac33c83e9257625c44ba8997131624544d484170a4a05a41a7861107b221ba1a7c5190b490726045934f1fa64d3484f808b00be064400290ab257625d44c588e5069e1a640b483d9050e08f43eb81c891f703849bd434f800a42ac33c83e91fa64d3484f92bb12e2265c48a84170a4a25dc4c088fb011600cc02f869d21824b8481380e102520bdc41383d90a360d3c15d810aa5ef022c84281d9213e04c409f9027216e4bdc84f808b274e4d3c09f90b7275a001485592bb275625d4308898b13520f643a4886ea75b022c002865525d642fa9d5c005215619e41f4808b257625c44cb8915082e149422e85a8a74f427c09f90b7000a022c34e92eb104d4e8640390b69bbb2424469488d800a10bc33c8ddd0d22223299bc18907d2232448a81b7266e105a9cdc67926914e66045805f000a10bc33c83e9082e4c9c29290c126f70cac09453798066498a9b7c47509354da69a6808b000a19e43538971132e23242cc902700ba038490e534f83aa423a9a6c08b0ca24d3a93fc1892446091c93f533983d6423a988d2eb26214cd601b932b80b601f298cc00f019d1b16002867912f61b12940c189048e1cd4940527da4fa1a92968c41712362574962c9790e921a9292dc8c9122a06dc20b82f71bc1485e34886cd0c9d485693190268ff71fec3e19209a4fa1a9a753c05d2429263e00386a48d8b05a4352408b9d4e001403d8427086610ec85590b7011601140258049210a409c34d92d081173a9c002807b087642dc21990ab084e022c84786c5131e146402084050c7619b485f841d0a4a15342a790c1204e19dc90b87ef0ee21f244c68981119e4b6499a498f8d8a3a9c002807b087642dc21990ab084e022c847898f0a9e01ac0e98423210a19cc34b8693218242f490488d3121225ec9b790bf0caa1fbc39886a2a41301ac21181890ce64eba4c7d25b1d4d24ee34b92c491c3263c85e46c59d4e001403d843b216e10cc855842711c2146402084050c761b14813854f26f5238684f93991d4d099e4cf893a80f73a9c98c90850096001498c908511c24824292807b216e4e9c9d08fd326f2409c2af806b2182099c99c4591902a164298cd3ad2655238699592090a4a01ec85b8ea7000a1a74855846907d219e40268417123625744bc93a5027a42fc7e993192576194402088e0a63304f47e980050fd61fe42c890c0a413022c8478ea7000a4cac9b4939b269a430433b931901c24eac03581d323fe421417b8189009606dc469890912f648229d5d319000a4d34860867727364da4995807b216e3a9c34e90ab08d20134993852b1236346c4ae835b12f247fc35393a5001a194447090bea6333a9c03d9319216d4d369cd934d26554e8603d90b7027a3a9a9cdd379204d4e268d083daa6f301ec85b81371d4d4da603d93a7216d4d861f4939aa67f1a6418d92c8a65701ec99590b6a5f749642e880e909e94ade07285d0a437147c95b4ddd800a1a9c97d8655217642fc97686cd111b486c85e407b8116423c753800500f62234292854d0a9e43048138049026a427c6ee921726724cd290bc30726693776002888d00f6153497e48998cee485a446c08b211e3a9c6ee888d00964cd2446cddd00f63a9c0028899204e22349b49361218219dc9bc933f1fa54de6035800523fe0bdc18c9085031206dc469890912f61a9c22186550a3242fc41085a6a6d3001497e93619132409c9878ddc911b01ec44c902700d60014447888d26c224244ae908512f623440c4867b036e0bdc094801126d243049bc86a70886194432a931b217d4da634b8443180522666ee807b000a4d84842867b1132430497488d3121225ec9b486a70886195485f936f90424e7a9b4d3a111333a9c6ee807b103604bc7e9844311314d869d68ddca6b71cc43524ddda13e377403d806b26b63a9a3e3c189036d16660c4867b26d101ee753800521560fa433c804d00f6149420b891b122a25744cb8979110e4eac95d8655217e145c9b0936e80f742ac753804d0b3243049c49027275601ec84287c7024d4d8601e93608f8f001433c82f72666234c484897b13224aec31787c6a75f4e540db407ba15601ec9d6c08b03a6423a9d5c59927434de486053898b324304855807b1d4e)))) (q (q (ReplayFast.packedGroup 6 0x32c40908c98a6731714314533796e22f2c1a48b96a66725c4355c6ab0c561aa2015c0d90056020443b50b3894a128c859532f8a4225aa68dc061083d335e61e8d1b0242335a85ec06121794c7e3068628a623427421490a088eb40a42149024811f11d4047530d9bb61742985d02b0856409219bc3d1066d4c263e3930790f22342980c05d24c6004409252e1a15e3e24841908d234619ec97b80d312e21a9432988e5216124ce4998f8f1f123e0c3a59281204d24ce97084d11266034c9339301215e409c8445301a5ee420c31792fd8cf2105297bc05126c54b9633d81b4a5c3468c3a5908925bb4e5493d4937926e25e2968c69308454b2e851842b21394af67c7842b1f114ae63f786a2a4434ad44729220a56b42342159092a53319e43a58415250349e4268527f9f1a10d47c740c980a209140da92d5019143363a58739219949ee8139301211d49ce143927b036149a6856813f1fa1496e3178f8d2122421c929c687048a49468e99026a49b11e423d90b1248b19a420152218e961d14865521d8d72205c40e92158efe193a904c62f1f9e3d8c7e69203a16e1a1c8f4c24523a5479625184a11f25475606392d50369430686090ad0856430a8e9c91d1bba06d28e2c6110fd616a28d1d08d0e9642ba86bcfd708563f42860c435085242ba85fc69b084542f63468422907b199c41e49a58d0a49ca2b4c6910ad1267e0c792b493330f4c92849978cf649fa4cac67b2691263633f930a931701649c1498380c647524c0c19123a523ee03488fa92fb10bc9d2496f808e4d8a4b4c04b2681259e02c932e92bb0fa4970495b80b24e2a4acc1872441255e922924092ab198c934415b829a056a0b7c14f02dd05d60a78174907720c441d419b830e066a0d0c187034106660c38198833f061c0cf415d829a05720afc14d02bd05660a6815892270cec8d14177829e05da0b9c14f02e505c60a78170837306240dc41b1831206c220bc3e9082d06d60c481b4836706240d9470185161c0220cc3e9083122f648988bc9163244c458490392d2240a49fc96912cd24264b4893e90f7242443d488f9212223a43cc95d10f1246e4ae891a8107260c04149279306249a48fc983123d037e4ca80de91db26544764901933e2402438c99f10e1248e4cf8922920b269448248f1934a23c24a9c981131924d64c58934912b266444a400b932e002a365c97d0d9518e64b786388b77256c2dd495192aa16ea483c9570b7524164a885ba920725642dd490192a616ea1bcc90706f1227e4818378912324141bc487192020de206fc89f01bd020e4488082801721c4005487990f2002a43dc87b001542ee3248706a16f1a1c02c84a3082942ae349841ca13f014c9c8508f80b24cca3c4c4310f1142160c792b8833b196c0ce502780b24a627e9c60d25793e2e304924c9e4701ac8f44ddf80d64792076c15301d908360c9820c82d705440b541ad831e06b215cc1950571300e34b8c0293530f4c929497b80da4712317c05300b23e0a0b4c4910805022e1c48385065d001631790ab02d2016484280531f16022c002805d23aa234e0dd80d0919313ac2b046c585761eda317c08b088e022c002832980ba4e7211dc31d259106de33d8189241206da002c08b204e001402f862f213e04c47e993870c5e427c8138139216e022c21384510652015c8554235846a0dfc11d462f8116076400242e7888e1082002d0270116001484281890cf601540b4806111920b9c85b81eb211e377c96588d3121225ec4c889a90d8a18ba4d4c9a902d1377e045805502d2018418390c10d2e10844d4c447011525de223807c911b1a5c210462f8842001434b8693218242f43fc87350f9218bc35142e7811601540b480050cf60724860830705ce423c96c88d3121225ec3f9808b275a00143518735111a42f2464c08b204e421402a88c9084e00dc4bb46c58d8a022a4bbd085011601540b488e180c201f2464c329216e409c09c909e8d8b1494297833521810ca60458169000a4eb40e490c10cee0ca444690bd0d8a42149409338911b114443ac0610ff71a4c21046c588a201848e8434f8cee48249744329800a022c0b481c9218219dc22893ad00c2427c3fd91d121090726228854d066905a60458005215605a40e48329085e42dc97590bf100a1fbc983909e865305a400293a10652427c3628169000a0d3c97e45518d9a1c121a7d3ad0652427c0e48169000a42ac33c808b03b2154418e9085250223820e4c169000a022c81381c91fa604cc1a746c5a11e0b9e0f5808a839307240b49353211e0b9c04541c9811605a48558005039210bc1a7d311216d072681381690fd642ac00281c9210a4cbc860834f0ca219549a690bf216e14843b992e50f710d3e85580050cf20fa4362890911a64ccc08d92d083930ca40e4909e86534d4c0b4c08b069e42dc46481691fa604fc173c1eb213d05a60458875204e017400290ab069e42dc21781690cf2377c01980e112ee195485f852102160b8c173909f26ae4cdc860899712e20ca48d4888c86530ca4091497790ea409c070808b00ba0014855834f216e10bc0b489158cf24cdc90192ba91930014855834f216e10bc33c908f11920d3c85b8169000a21d481390ab085e062433c83e924b523264cb8971269121d600290ab069e42dc21781690266) (q (ReplayFast.packedGroup 6 0x127c405909c8c5f202c8454475800a11d47c1908309462f2a23ac00508ea3e1c7c6862f02723dba317cf8d027e4ac47b1447588ea127c84e90ad24d204e4958902488eb4234848908b0946429c93d902105ee04a4070813f24110aae05f8427000a11d41558f8f2112424c24f8447215d127e0289202855711d405f8005055618bc4818005017e11d4155862f084e013c223849f20fe420c3a584a30cf2105448b89351072134224fc0bf084e0014403883725ee234448d90b7093d18be21384470c5e3e0c7c28f8900aa19ec3a586ab12e2499c7e6886e8c5f013c7c8907f21061d2c25190a4855711d405f8005055618bc481c8070d9518be00280bf08ea0aac223842724a618bc83f9083094624cc41cc45d0b12496a317c005100e18bc251849e8c5f201c9ca862e906f1174848462f884e49ec24fc45d21590aae0fa8427088e42a47c18f851f12062433d874b0c5e1aac4cb897312e225d406992672382423c0da9027047e090c24e849f05561b2e22e8f8c85570bdc20b8f9307d2361c6c593270a4e3e5c34892c91f2a195430b886b106a20e441b890306f21b2c155896ca1533e4483f90830e96128c02990a58cf24d327c8cf91216a42327c8d2f70e96034c9994475817e109c00281eb1f2211d47c790892146429c85290aea14f128c9a450a583d611448618139214540a60b0810888eb3e440f580bf084e11d47c18f8700aa19ec2cc82fd11a2246c96e8fcd884e19547ca92eb088e3e349b08f8888eb3e4405f800508ea07ac840845d0272421a23ac04f03d6109c223845d1f9a427485084a312ce42dc4c6927b2152499c85282f70d2225c44be90a70ee61fa43f584749f9b013c2cc88d101a6246c4b890b725c242b27c8c0bf000a3f347b78f831f1e111c7c4862f03d63e1c2238f8900f2109c22e8f8d101a4d5c7cb8f910252038480fc13f1ec53e4617b927b036e479432a86530d223e547c886cd25da1f5c4f54fcd83d602fc21380051f9a40ac80f9023088e409485b926712e2109c22e902925c3203423a50b5a16e499c85a52dd901206da85ac97108e93f360f580bf084e001461e92e1084e01e422e92dd027e42d49588fcca16b42d49589268a5c3427485a9080a5bb42b485a9086a4f31b34976527392f211d285ac4a325b930f622380be926f1d1c30b84d1126e1aaa05fc005260202fc61e90b51ede017c85f8f8900ae07740ec81d51f1e3e1c7c286790e9649cc4b8897524ce24d420b852d1f1a00dc0988f630a32168c200861108f2134a939c6a50d5619544068f9525d63e3285acc3d03ba42d2867d279099942d60029301017e30f485a805f217e07640ea930b219d493632a88050d4d433e85791a3213a49cc09c8033215a4dac790924d219e25d449a84d30c22471628c85a2a19f202435550b5a056017c85f90250cf2014c251841524ce25c448b893503b207549a990210e9613448e286aa987b02fc98090b5219e42f47c48f830d0e3dbc02a81f112ce3e1c7cb895b11a2246c20b852d1f1a205c2d3813102323d8c28d8f95100230f2867d0b5017e4c0400292e1219e4c2e2518ba6a19f07c485e90252106427402790cea5c307bc85a52cb8236105a85ad0b5260202fc93f8f6ea443146420250b59a3602fc0029221174e128c857908325c2468c8468f210cf64bdc46680d3126a25c435286a90caa00dc85a924d25d6134c2c490aca57b195495ac7470d49494e81284a324a5488668d80bf2602488493fcbab02322c92939d09d02623f42910c1eb000a4094815901f2046128c85b927b24ce25c41a284758e8e1aaa19acbab02362e0205fc005017e0cd47c1805f217e077495e4335a60202fc7b7800508ea0cd43648f6303e204c47c34335a57a3e3c030833525a219ec9758f971f263e5418387ef0e66195497392d8817f02fc86bc05f2739433e17e90cea18300dc267c663080503261278c12817f133c68d8475260200140f781f1218202fc0f890810d9204c47e640bf800a4c0468d84cf03de07c4860804f21ae427484580370cc6128c3438245019232c43a68403036a4dc423c88cd07ae24d405f50d7800a4c0468d84cf03de07c423a90c1009e0bf486784a3000a4c04860804f05fa433c343895b11a2246c20c90d70232032286bc6c902623f3a867d08d048a1d341ec9272a1834094811901f2042014c34382450e9a18ca267cd1b000a49fc23a93012616435c0f5804f256a091496581b501a625c4466893525064bac867803700fa00549b18081218248849b8828507ae083c05a8479017e4c5406440bf817e060c30884cea6c7091496581b501a625c465884c3262b128c857865526231ff435152cb8cf61a1c857527fa10610ac84450d7800a346c23a92eb006e4c0486b807ca19f433c21590b4a1af4b2c98582fd21ae4c4493f8b20a1af4b2c09890d6a623005c28c93150216058c15682eca4ff04645c450c19e4e10ac7904cb1848a475223ac005196211d493f8f8d217a10a47c44cb180be42fc0ee90c088eb001423a8d1b03e2430223ac0052602238486081ef196211d4027931126c610a425190870d0e256c06488d126d3246c08c8418a6c704e485648e1806e23829a9d029204640ac8108679101a4d3e3a5934d882a001c3555253a03e0144812925320414d2617e927a99634244214908c9933) (ReplayFast.packedGroup 6 0x439c003867b0b324534030845101ae480c351897101a642bc02a907d0a9e346a901c0070caa47a69759180a15f19ec0da8247215d16668e990e70cf60754889800700b24bac22e91810caa166406989710e921a8a8e9c00708ba435a8e3c93d12a142a68548972a34716f42b250a58c7610827c4d1ed12e61a920e7c4a32531001e01b9171000e3e248a681cf214a45ec02e90d188be01f2852d0d300ba0754889869d0cf210bc32b8037214a44cc40686a703ea25cc4b8819123da499c92b901d01c201f422c802122c6434415d82c9021614848c050d18336067c10b80011ebe105404284a31f7d429632b842f0cf201740ea911300fa0764873805908b2458c3a5849f214a1a920e7cf89229a001c8b881e922f6073c0f29132839f43440e790e6a1a300d4406842f00ba01f402c867900ba0754889845922c61d2c24f86ab214b3efc4b89267130a149420b501f83b644ca7c4c037214a001a4bbc051048a19ec9b840d78e6a42ba02bc16102f9001e003914d00c2035c7af803112ed013e2489162800f41f402b8fbf009e035c7af9171081214b42b38f89203e439c0ee917b03b2073c33c842f2266434c20b880d0cae001a80fc52d009e00c40ea9113048a1a1c80f917b23d2422484ed1630cc605a280fc687085e474c20b4f899f1211648b14f89a0fa14b47c98fbe80af035c7af907d22e2407c869909d084e3e2487381d903ba44cc8bd880d0cae111c8a680570a5a19e420b8007800e4aea867c26901953e262138f89088e45327c4c055010a016c2968687082e24746ee8f88a13b035c7af805b26d542262968429082d407e0f2909c81af41f48b880d71f7e422480f50c7806a01f280fc05b203d422606b8fbf22e2109c02d907d03aa444c84490e7027244cc0f281f121a645ec01682170cae19ec4ac88bf23da01fc4b9914d0d4a1134861c74b22c542260ec909c81af422421381d5222641f48b88447229a159c2968139165a44cc08990c301ae076487350c3805a079486950b58226002a844d07d22e2422485a8bab0af604e419a8bb106b644ca85ad07d1a364534217813922f607c48995089a0fa45c42b38061203f01f40198133203907560ea901e9faf01849c241d583d644cc7eb81d5203a07bc0f0917b21a619ec92b865721113f5e7eb81e121a53f5e0ea901d084e42d40f5913325d646041658fd71f7e0144017865d033e22fc069859903de45ea2ccd39d0b32017483e50b5884e3f5c7df805103aa40748b881ef22f610bc33d914d00c207ac0f0913321a6495c45f80d3036a093c857c7fb22fd428e8a6806123cd07560ea914d00c2428c8b88451270d07567eb8fbf00a6428c8b8803303aa439c857938703d601740f781e1226641f48bd90d312b6195c46591ed216a10ac8b1932f0a32460420082c90922067c0168f5ea16b0bf496e50afa14611748b850a380663f5c7df90a320fa017407090a5229a014c03e842703de07540f581e122f6439c89990d3101a195c48a50a9a3da067a852c05d12ed428e0f5909d827244ca7ebc1e121a607bc8bd8657213a07ac89981d521ce016c99a842708ba111c8b8914d101a3f5c02c81b712e20bf47c8907d0036245284ec67b203d42268f6897310121a9a815c01b0215409e226807ca03f07548734fd783d6078489990d3101a195c3534fcd84c24a9a160c889110e47b4069819f24ca06d43e3839b058208041e2887111e60c2a4c2c0d31f22423c00d898480ff1a1c02c818907d2034c9338f91211e105c03f811f00153e5e3438059048e12849284f918d0e01647c7c0d31f134cf40da4f8797ba2f8c2b68bd4987b09a447dc695239d1b2e15d810889a3015c9b042ab8f26193a05fc4d1055602fc47d8f6f03b23e1c09c86ca91f7134461e82ab017e07740ec86cb1f0e3e3c7c4856b101a23ec7cb852b105a2f7247dcf8711f6407a268c2ab03ba13427c1c74d0999134615581d9017e1174268422984521b447e6493780a6427c12492d289a324dc85190c309a2001425182ab027240ac5e2852b027e434447d8fd6926f134405f90891f06001426884a3017e109c40389369f07014c00284a3084e3e0c8134f8d8e961ccc84b462f855a0baa268c0bf09a215ac7c644d18556076484482ab00be02fc213800509a218bc8528695084a42bc8d18f910d5625d4941893500be1a54212908d006e427421390a9047a4d2a854c695084a42740c891cf24d242a40b0861709a611e49a880b70036041408382ad075e148417650b38aea2f72854cf210c2e134c23c847b216219a436684070c9e14843f08933856a13b2268d089017e109c0028c3d215e42b48d18f910d5625d449a84d1126642b2853c20b0c9d42968e390b2a14314bc3e4508983aa0aaa843d0cf08291c661248718a10714842035027a122409c861508184922d6a813c679269d409636a8fcd810e08327c9c4a3178918be85680610c5d3e46857880d21393e3622e844721593e0e861880921413d8e2f586289b170f4c1c74d8782ae337e308817c932f312c08b8cde92db17b441f49338aea2f12481c52d178920e63498424906f01542cc462f894a109434990c688eb241445342ab817e109c03c82ab0d82119c22981ef03e211d431790811016421a317c62f1f0e202c7c6462f800a014431790ad24064242317c0050c5e))) (q (ReplayFast.packedGroup 6 0x14448bd86750d4a194432a918108aa4eee28b93b9808610129dac62708aa1382956c049004a4ab29a5c0250cea1ccc901c75d00ed3c8e288917b0cae001c77c80490a8e00047af802522fe19d49a580768a8f3c8c2a3907c9e4714448bd80071df210e48b18433229a10ec79191708a8f109c288917b000e3be421c91630866453421d91711cba04bc80e85190c4e48c42d18483091a01fe2a385410ba1000e24185d0800314448bd80071df200042138439086610ec8b1914d22e200f42488169080218ec28c8ddf00fd0006288917b0006434c32b917f0cea480c000934ba5be25e49ad5203800e3be40228047253e3efa000c0010e33001c03b8ef88c5b04dc8b840038002001c77c92031f7e011c03b92031f7e4d2c8a6917f0a2245ec33a888725be000c4bf897922261cd4352862d0ca21c640b484a522c5480e9a593b32299267e0e691328007001c77c80470a2245ec8bf888701a6072c873824f25c900069a5914d0a2245ec8bf80071df2000401180030052009c869901d0ce205a48b18733276a267c7df92030396439c12780c725aa4b92901d17f0a2245ec8b187330cea001c77c91130ece32c45d790e70886073490153b7828244ca4cfc67102d20214033899f04561d9c5e4499f933e02c29dac0071df200a4869934b229a19c40b4916322fe12947df93b380ce4a7a97cd2f922e105a62208168a763058407093ab85be04129a5c03d000e3be4026917f0a2245ec33a934b1f7e263484f84ab21ce246c4bc927722fe3efc255851122f6001c77c80292756434c8b187331792072c3b353af8a3248c29d5c51122f6001c77c8029004e434c80e8671092205a4203845526a314848b8897d23014d2e04280071df201348bf851122f619d49a58027203a4d4423c849122c61ccc2509086a69702140038ef92696458c24893ab26a245c49d6c13d20394d2e0038ef922fe14448bd867526954eae22a86270922136a2ccc6750e6612842cc53a580c603329c1c08500ca0332449c66308ae05a2288c0071df2224c8a69383084e0774218842d22e2458c364937b2266208c31385ab02fa060c28883ab02d54e0e8bf8893229a19fc0038ef9009a4e0c8898663274a439c1238f97036a458c468845725be05a49d3c077004a3d7a9d2d17f1126453433f80071df201349c181d121a64e94014934b22c54e96331845702d23d7c88980071df2434c0148077111247b410b9209033219740ed918122660b1c80e93a180824cba0b4c03d02d14e6e2408927120d4e2e0038ef9086e1b248b848939126019c8fb52f58cc60b2a84ec68125e9224e9c1911322fe001c77c8fbf26f644cc44980d32716076c8734893a6f644cc9cc80071df24e0c889804722fe221c4498077213a3d7c040939b203a496c8a6867f0956076c65890e6a73742747af84272732198c02081e70806434c23c8217013d427621380071df207748a6925b203a00e43649171086e42729ccc0071df200a40f390d2a7231b248f4538b8d0225a29b0c2c926c14e1603591e6a70707b4899937b800e3be40a0813b22e21b2480e537981a64d4c0da52d38d0200949695363827644ca9b0c65d033d4d5e40f9180a6a708f4068534f8cfe4d36012934b894249da999c4730db14c66003813b1df13e460318f9083bb00f40ee53158c4e1382970c13b2039494611e9250a5bb1a0402592d3849e4a6603b927ba51606d203fc07f20f949a609e9170a4b7001c77c812f027a41f44d59170a4a7001c77c81db1356480e89991e9828245c28e9c007025e3be2851c12f20f90b2e222840283bb001c77c8427085a42720eac117170901fe097901c800f001c03f81d5229a0184228936a83ab077489981d50cf20b2a0eac1dd22660754165c1f122f5075603f8031000e077489981d52226480c165801500be016c8738fbf25ee232c06991ed12e23e3c8b1846303ca434c2488401016a1464107901d005e2562165c07f006201f422e800680ff0774899800703aa444c7af82cb20fa07940f881d921a645ec8738217005a19ec02a8959117e034c9a08fbf00b6428c213845100fe4532851c1dd2266076487381d522260b2c83e805503e245ec33d81e521a63d7c016821712b222fc06993411f7e016c0da823d263201f27c7c74b08561a92165cf5f03ba44cc00381d5222607940f881d921a645ec8738657042e19ec90488bf118647b4069928312e64bdc7df82cb22c61d2c3528285084e10ac123914d22fe153c85542cb800e118c7c78f232299077600382cb08ce0774194907c83bb04440ea911321463d7c165833903d20774869823521ce0ccc10b82fd1675428e00382cb08ce00c4931907d0d9204c480e498f8c4e16a22ccc98f08290b2e165880922f50b2e00391d321ce16648bd846705961a1c85142cba3d20b2a904c02d042e49928f4c0072412434c32e91e8a41316640f4917a859716648bd91d321ce482483e90af119647b416581e921a50b2e2cc917b000e4bac3649181203a0b2c92952098b3245ec0ea911323a6439c00389ab229a01649048fbf2682232c8f6859922f6001c97586c9230240740f482cb21a6494e017819ea41316648bd80071356453423391d321ce3e3e02c805d03aa444c03e800f004600d401890d31ebe085c9328f8f117d42be02a82fd0f8d16660ea911323a6) (q (ReplayFast.packedGroup 6 0x304293917b1126458c9c580dc8a4f001c77c843b01bb037404e8f5f018201040038ef91f7e011c03b8137028200a483e91332762434a270d18105d2148406fc1ad080e02bc08440dd82d2439c0038ef91f7e011c44392df01a625e4293917b0cf610ec4b780df0f8e444c06e84e12265149e4439267013a3d7c060816921ce3efc0038ef91126458c9c590b7229a11148f3806b055304dc83e40dfa5be25e40b490e7000e3be433d843b26450276060804102d2439c7df80071df2037c8bd867b05524cbc8c08655013a45c421d880326361c54353409d81be45ec060804105524cbc8c0865502d2439c33d80071df23efc0408025008e000428c8405080218ec31e867108f2434c04e8889119601dc0da8969087208f488991630eb21ca204ec0071df2009444a91ed013a067c0ab86ca855305a487380071df23efc213931b110e499c154917108aa110c8b190b722990aa60b490e7000e3be406f917b0cf63efc213931b110e034c02387c725be25e427082a92265147e322938e89c305a4873867b0182010417e880d20fa1a9c07086570caa434c8c082e9240d0aa60b490e7000e3be47df80df22f619ec98d888701a625a488992df12f2037499140df9f7e001c77c8025018205a487386c922e213848a686870862037c22b9163094649da06fc0c10d9245c40038ef909c24534218816921ce1a1c1f486631f7e0204012804101de06240238e5b1cbe100c23c931b1112221c44a887701a6499c04f809d036a423c26884170742092c12682a90a4e037c44f44e18cc6030436480010d12010422284050a1a13842e391e7083a01ac2b244e18182198c0208445080a147c16580010d12024472e849b24361d5420e860b09c1030680e80071df203049b144a9858e0662060c0071df24074934856b244245ec92d911302d2439c33d80071df20ce401381891f7e011c97c8077110e4b7c069897925ca1f1c12680c1229a4b148b192b501bb195c0ef90d281b719c49dc40c1804e011c03b888724ce22241f49277082e12a4060887701b2037406d830b129614e2962c001000e4b1477c52f9800e3be400084390866458c8a692c58d26377c851525b82d2439c0038ef9004e3efc023800125ee234496f8077025e04f421c843320fa45c48b1914d0d26377a910c0071df2009c0b490e71f7e011c000868924b604f48a691710d0e208c0f691132682234496f8077085a458c8bfc7552585407e30b84d282d305a48bd901f02d24dec8bd499f8eee0ae218ac9450a6905a60008695133e453403680071df23efc18a9113008e05a497c50c3807a10020b4c0010d2a01b444e80071df205a403b92df12f2035c40386aa81af035c3a5844122c505a6000869500da22740038ef9004600a4013802521a640747af81cd0ce244cc0b491630e9645fc843c4432441267e0038ef9062a444c7df84330cf2267c8b892c5005200948698f5f039a4f0489984912186421a962c679000e3be42198fbf24ee128c8b18455258a194432b865521a64eec8c052c5800e3be421986791f7e011c18a911300ee4b7c962499f800e3be421986791f7e011c4cf888724ce134483e8069082e14949e29133063247fc9d653c5800e3be418a91131f7e011c219899f25be25e440693c38e921aaa8bfd17122fe267a843c0071df2011c4c190d3008619c433c8433278211e49e1840508aa458c2519086a787001c77c851925c14f060038ef923e24e9c22a851922c64074251802724ed4efe2ad8424933f001c77c8077005205044cf90d2a77b195c90453a78ce2010c203534d811248b28bfc80d25be25e435549838cf210cc01487338cae480a354c20d071d151e36a820c862b0c540eb917a862b000434a8fbf000e3be42a386a9084e10cc18a914c8d53001c77c80470396434c01480768a8f151c0e590d28a8f000412f80071df21a5432b8029111247b40cf82bb03a644cc9b0918124ae40742a3914d12f601b44d484248a8f4b7c4bc8001000e3be4219867925761a943f5880d0e5645c4394851b0a23192431e87b880034d34399907d0a8e00047af80071df225e496f931b1f7e018c9d380071df200047af854712f24b7c98d8fbf12e245fc288917b0d52434c9ad898322254d6e32b86750e6a3e24904534da2fe151c288917b0d52434c32b867526b54c6e012804700ed1aa68bf851122f61cc4354917126364b7c4bc854700023d7c8bf851122f619d40038ef90d4a4ef4328865522c6010c8c0934d0a2e453422184048d53001c77c917f0d52439c025854700023d7c9698fbf2636221c069851122f64ed69a992e48d5314448bd917f0d521cd40e591128d534c6c96f89790a8e45fc288917b0cea1aa4406899ea6371ccc83e80071df24c6c02293a780960134873914d0a2a45c40038ef9027a050480e91330632473298dc547000e3be400093a69e47009403b49838e6641f48bf851122f619d4069898301a20bdc12e87c721cd1cce2a380071df200047af8025009201dc79190d3000e3be4024854700023d7c8bf851122f619d496f8979276a458c399934d26961aa48a686510caa460402193bf226620348b8844326354efe79190d3000e3be48bf8049110e034c9df53b5800e3be49da862ca77f077c0e69113213a439a9dad2df12f23c8c86993bd0e564ed29dec54722fe) (ReplayFast.packedGroup 6 0x120406fc9271159037623b85d081af01049224085837609b2041cc851a460264602404f80d6107a003c45321790006000804f01ae037c0b4914d000e1a1c87381db0109001e12188c10e320774000804f01be05a48a680dd01ae02f40038ef91cb6397c15e907d04c2444c154808503b6439c03b818707d2222444391ed01a6499c932908f082a105c10a8211060a0c0c08f889110ee11c40414085809e001c77c80dd11820774121871904c2444c1548f5f010a065c00081f300ca433a15ec2430e320774000804f01be05a48a680dd01ae02f43888e5b1cbe018c1608889110e47b40699265033e12741cd911303ae07b47e690e722663d7c84781b5057a084c17d86ca893b000402780df02d24534160888701a6227c031824311821c640ee80dd000e3be415492a71ebd090e121901d0e32037c32e93a123010b0646081dd0c59098602782610001090e38c81dd009e037406b80071df2230498c913303da444c8e9907d00c6090c154929f1ebd090e121931922661c6406f800101ae1a24328865d26ae1b0a121c8d50002013c06f8169229a035c98c913303b6439c34381ed2226230438c818703ba0fa406e80bd000e3be472d8e5f0e561d548b1807724ee4dc444488871116127411f824301a64a0c8478289042e085416080d9060621dc04188908583252c8b88001009e037c0b4914d01ae4c6489981db21ce1a1c46080dd03ba001c77c8077110e499c20b85250d7a1c6472d8e5f0582197491085a69297013c06b9319226607b4889871911aa001c77c80010e56230406e81dd00ee222c9418289042e3d7c042888724ce076c87380df02d2453434384d11f2241f246ac001009e037c0b4914d01ae4c6489981db21ce1a1c0f6911311821c640ee80dd000e3be41eb88d50d7a01dc444888723da034c84781b505ee09ec8f5819891ab000406b931922661a240038ef9027a45c441189549183000402780df02d2453406b80071df210c4216917122c61d5498a471981ae001c77c90d303ce44cc97080d703ce44cc00393911df10776000804f01be05a48a680d7000e3be40118029004e00949cc90d3203a3d7c899818f03a21b2404281dd21ce45c44c5907d00c6463206fc42701ba001c77c80df00ee035c22d9171000e3be49cc93b681bf035c222914d110e034c44f926708ae458c22d9171084e037402787192266076c8738687211e422406f489f81ba013c000823d04d2439c44ec68703691c660038ef901ae116c8f440df882e037c83e426184c20344027462d81ba1c62154c8c12411037e17b85251f7d037606b80071df20124025804d20fa439c929914c81af013c00080071df2035c025804d21ce23548a640d781be453406b901d00021a4c0278067000e3be421280dd01ae407400392691df1035e0038ef901be453406b82a91ebe00948bd80010d26013c033889d02d211048b1807725be49ca154c89f21a600fc000804f00ce05a40c780071df2021401080e120fa110c31640d7a2f6035c404913281af037c8a680010d26013c033889d000e3be406b897925be1c6401293b31ebd035e8bd889f21a60734873867b03be444c06f914d009e019c06b917b00021a4c0278067113a05a444f90d3000e3be43528655088646048b8852123c2038415444e181c60ae206fc0071df2496c0118027004a40747af80df22f619e40038ef90866496c0118027203a00947af84e1082e25c4069894a81bf227c8698671000e3be48bd84330cf2037a270c89f21a619c40038ef922f610cc33c891b12f2037e27082df01be14649a844e1913e434c338917b22664934270525b800e3be48bd84330cf21c6444380d324ce252c20b45478a8e0e3a910c5172301476e0328c3c9f7f018c8ed494b8a4a227c86980071df2252c7df907d24420734899813b25624072910d0e7240f4e548474fbf800e3be409a811b2266423c0e690e69297013c032806321ce41f4469c11b211d227e8bd804f000e065c32b894b229a227c03288d303f1261632b80291112221c8f680d312b2067c972839b04021c52469c04f00c641f403290e7000e3be4219804d10de04bc09b901d22e24c143fe9180913f001c77c917b129645342198679009a013c7df8f5f2146234c873889f117e034c933908f082e149408d898520f9234e02788d30001428e01488c127793efe0038197009e3efc000494b832e013c000800700ce252c7af8fbf810a3f3486781f6929745ec0008693009e019c44e80071df200a40cb894b04f24ef40fe81f7118e30f496f831900ee012483e494b8002013c889891784c2034246ac06711a7234c61e489fa2f6001c77c802912b2084c10e820f0cae067c000804f222609840cb80bd0e22396c72f81af0cf607e438a80d312e21a9439583e5053d1c5633d804b25ca1f1c15183c50d97095c46e88908a4f1834428416980ce1fea06ec54f2145030643f8906813b189c0be404f818205a487380071df23efc0238e5b1cbe02747af80dd22e21b2428c917b0a4e434c014824d00ee109c21c804f2461093632b80290cf6011c444888723da034c4ac819f12de4b943e382a30736092c12688ff11aa088a293c16921ce030402080dd22e21b248bd8519013a3d7c7df8671274e421c2028479092245342139163216e128c48b89350e8e133206ec09d1ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x86c2e785c3006e324424d93cb1aad324650d93b30eba00dc637821b00464f140c38041033a11543fd8d5507d235fc8d88d47010232426bfc15500a603346a34c91a19e3522640c151013931be01b8d4497df198440e86c28ebb4ecc3ae8c6f1ae61a4c9cc8c910eba35d43a28a1b004605449bd8d6b0cb62fbc46192830f960a22637c75d2766286c0118381071a08dc2e191b11aca480c6bc8689190210b42188d751aee010c3aa895526f620744238c6f1afd320601192031af2013403b8889110e47b40698c8103a235b43439340990335ac32d8befa6f649946b5475da766286c0118bef1902392c3ae9203277746c46cc5203809a1cfc32984330cf2480a3aec04d07d2086c01180810eba010c0208de51b66061c0ce90cf917e230c005889701e2026a3aec73f0ca610cc33c875d2635392e6db821b1c5a1cfc72588cb11c60a1411e80411b5a4e446c992f71be604bc09d8695239e370418c8e149c97173c0a985c90b8617340aa91ed033a47f49864db78d263246220842099032fbc10d8a1b07020e3411b85cf0b86126c9e9847b1c76010c39f8005030e4ef445f88c325060a1411e93911b2a011c7254c65884e10e40b48e2c97df086c9d98a1b00460e041c682370b9e05442e1838b1902065c0c3865b241222fc9e68c65093632441f4804d055210b4720804105e636bc1668bef18c60254078800a9923173c2e1849b0cb648244618897117e061c10d802307020e3411b8c91084e36dc725c02302a22d0458089b908f60254020800b01e236ba6dbc009008e027c23d93ba9923196c90488c725be230c44b821b05524c6c004809f08f63654714844502d13196640865b2412231c96f93b31436008c0aa844b18ca0aa498d804d0096364c8678df298cb1d542e18381279a211c344821b071a08dc6328431192231bc7254c918eaa1a24648804112aa36dc411813b1c4932463aa85c30702211c637c743106a3242632c38104360e3411b838718ca255441183e718de3852632ce35032e0e042e1838b0b9a38ac02082f31b5a148c16684f918c94f3632d92091186225c344821b00460e041c68237070e19849e6809f00120204154842727a61d54361881f103a0f9c9ea8431028238540b48d90a7ab31bc70d53d384360e041c682370b9e170c24d8b40a7a34f4471484371c554f4621684311c714f3632d802308f601049e6842708ae1114154804d1c514f3623d8479244a145c6d28daf027a38e29ddcd9502d238a26d2c6890b920e1c3aa92c310222142637c74307b231ba640d3b31436054c0aa93bb23fa086c0388381071a08dc2e185cd03e64f344238deb190211e49e886c110460104291922499031a24640875500824b0c6d28823027a378a640c5cf0b86126c64053cd8436207c9e6917f8d1245fa9e8c68908f645fc00253bb83a24eea9e7c155219d4eee9e793bb14354f3e0e881db1bb14f361c0838d046e173c2e1849b000a4f2e23d8b40a7931dbc43953c7a3da238a9e2c043006e35329e0c31902454eee09d80411b494ee61248284a76f0d5c0bf53b38b920e1c429537ba7664dec6bd53b3842e086c6f353b1a76209241228dfca763173c2e485c30b9a36341238d9ca723055406a538f81aa363a50dc381071a08dc0a98155272238346b793991bae087c01081910c8e286c6f7938f033a381445f868700b2034c0da823d01aa29040618d8ea733054c0aa91fca7234e440a981552732086410d8d6b031e00829d6d28b00ed4e661c0838d046e054c0aa89b700414e568d8826ca723054c0aa8d7b0042063c6f3821707020e3411b89b6a71f10849c5c447088a07da9bdc2191ad54d8e8d88d6482e304640b852558be60ecc92a5357813205729a8c6e70de6193a97cc4bd0bae02640ae80df25f14cbe1dc85fb24b621143c992e0a64723d448753198da6174298ac5db08e14c160e181f6a5f3175c7af52e18de21b9432752c58f361eb432752b58c8a18ec3dc52b18cda4e8420292a7815605aa939c7510f1d49a62fa87a124b70ee4421525389ce15c427f524da69a17427c8c5fb1f21088e1ca827b0445488632487baa3d719bc0d651e98d7a20b28f0c3d523a71f5413ac60f10a109c613a838504e1088e1008222a31b139c48251818e464d628bdc60d26b145c62f68844a2c71e2c16840ed89e203b28a6c3ad108944ce13e82010dc202641114fcd8c1e48f20eec3c90e26182423680c303b9090e1d082430f1622c44d18fcca2270394873c77909e9434e1e38117061d13863bd84e091bf1e8c176425791be095a85ec7d710a123ce43888f30611237e45d88dea0fb19bc3358846a03b080413e82229f9b1b8c2f1883a9f230ee44224f5f88da120277cc7a31085397e333878e9cb71f843f286e98dea1ba432748c18bda0edc30683d3108a214442986ed1181252e1db894a9a47068c1754c858b8e126a602c6690809172e2e5849a931723d445b494b8bda18b246ac66d080523063489234913f22c44a041778c12030c0bb489183460bb238cc4eb0ac51b2e23684b28c5b1be44224509a3ae12ca24ec697083907760ee84b288e303dc0ad4453871208ca182c38504650bee9818691271d0b0e49e84fa858314242e842bd82360c2a112c2c30449098647682d084870e6c2ee809901fa057a10ac0df02bd07768eb8176823f) (q (ReplayFast.packedGroup 6 0x9ec59f4937810212ac49b4a038b920e1c42849ad8a9a10923fcc2131ab2351409683f7071a054c1c0815523fa08c46a682170cae4ef49ad91ed1abe25cc36687f9135a1cac35286770cf219ec3fe88091ac635546a78d611aa6153499f49ad8cd2054c0aa8709091e355c3a58c7b14920fcc0104213825a054c0aa82131a8a47f46a693bd26b647b46af8973100e1fe60aa815323fa353432b86ab25761d2c6aa8db71aad084e403812d07ee0e340a9838102a205548fe8231042635ac32b80290ff225cc8f6819f057604dc09e8d691ace226602087b68ff305540a991fd1ad6195c355922325761d2c6be8d731b6e35d2109c7f9277a47b410947f982aa054c8fe86690ff24b7c4bc86ab24461d2c6f4800510df123c93947f9804a054c03b8141026e012c6ec8db9278237523aecd811bda428c9ad804b008e398470093cf1b411c5638a86950d22380238ace610d3237f21a7c04d082d084e4b993c2836f1b34946412d825a0e040a8838703670f9c0bd412d842604b470583f702a60d3c092812305ee0c6418e8def1c2606cc5f78d410ff206dc025875c8367384c3fc867b0a4a054c0aa938b0042063c6eb8657036e22640288ddd1b1e4cf40d9434f82a6055438a834f004206446f7434f9b7a01540968e0b0cf60fdc1098715271635bc1c68153070205548fe80210462375c0168657069e384c4d68137026635446d484470b223814708880310dd26b602a818902a226b45018a3f144e024c089811726114e2e2138435219f381c701c66904391c5638a821297df10ec3aec0371aa10d3e3fc834e8e2b36f438a8033026636a238acdbd026e3542109c12d1c16084c38a8e0907ee0e341c085c30eba109c01b8d51087210cc7038e050086010424782311b520ffc28b90cf0c86210c3864a7b82a6153c092475d842600dc0968e0b0426350438a80231c1235443ae807717de29ec7014d418cae010c6eb4a7b911247b46a08e13103629ec01180430082375c6d4819f05760b348818e1094f747b401180431bae29ec0cf4d41a5be25e433b87f30d4d2fbe44491ed008601046eb92571b511d76026804b009238146f785151b791c5633483f6842738241098c811c11108e3348455043b123c2014213825a382c6a08d6f07ee054c0a581551c0e00840c781910c82375c6f7802d0cae19ec3ae84230d4a25cc4b8897923da034c96f9265033e08741098a7b180a49bc2218d511c0a4d3c98d871494f7146428b8da9059a3842211c18f1bae190499d83810716109c21c842b080a354470285190a2e07242118da905e638447098593059a1fbc53d475d825a382c3a38e06825b054c0aa875d025a0082497cbef108504b60968e090eba0fdc32f818f1bae0e041c586c908b636a420285171c220bcc16689be825b35bc0c78dd7005a06443ae933b07ee4e3c213938b08be38146a8804d025a24ba9c7c18f07020e34118864b0cbe170c9c787070d8610149dbc7a110854e3e2e483870e9e214a096c1911bde0164343815301a6499c26884171b7a149409682f7211d4cee0a9815526754c16321870c9437197c3ad84610d851d761fb803700821d7422d8a1b2766004c32f838b0b9a318e3a786cd243a1b0a50dcda91aa20e341c381550ce61a24347868d1c1e37bc1378e05009604bc6de8a1b0a4a4b3c17b908f11a2246c20c84ab271d286e0a9812487ef286c1fb8e0d1ade1d740218dd7043e01046d480371aa2008c0ce88c3118e225c96f8c631c164c14703847b0872027c0048076a60b382c6eb819d118e4b7c6a89305219e3814026843300ed433e6ef90cea60b35440a9812f260a048c6de4c638086375c7068d6f033a22fc06980411b5200dc6a8801307020e3411b8c63276e4f14702868f1bde423c09782f7259e36f2631c45b1ade38346eb821f1b520e041c682370b9e170c1c5849b1c0e489423d85171c220bcc1668c62a78b116c3318dd71c1a067445f821f0cb6061c6d483810b860e2c9db8e05278a1d545f788471c220bcc166883518cd4f161f48e0d0b9e17242e185cd2306383c32786c70cfe4f229dbc9ab219f04bc6de475d806e35440208da9027a38221fbca1b0eba0fda6d2d1b11b3535fe6408e3c992311243fd43f9827638821fbcd7b0046010c01b804126f6379c6ae8db507ee0fe409e8e47025e37346488e4f12b222fc069815302764b3c0928e2105ee153c18c8e31211e37ea648c023025e37340a889ab1c62013403b842d027638f49678e210c4e4eda1fccd7b111247b49328199277a12a4328865d0576393c7108e59103e0fe463fc13d1c8d0fe61c0851707fe48dc38743f7806e35740218de7008236d401183f907ee31fc444888723da499c9328199277a12a432e82bb1c9e388472c844508b638c440f8e470f121ee43b98e5c98ff109c03b813d009a391c2218e308ebb286c01b875c98df1d5426e475d9922286c9d9875d18de356463f8d7f0ff6355486793c50cb601040ce91ed12e636946ad873f0cf210bc3524da588f2170c2e692251b4a148a867c75d143631bc10d8023278a067446188971c9646c46a34e4b8102027a6bfca1b0eba31bc6488c7f084e4f1432d84570882356c6aa873f0cf23e240ce4c7f9ab2086c1c0838d046e173c2e485c30936355c23d86290c2e31fa648c381071a08dc50d875d18de) (ReplayFast.packedGroup 6 0x145c9714a2782aa054c8fe842d1ad6085c5134d6b8d7e31da1f9c0a108f204b402480d70a2a47441fb838d02a60e040aa8d451aaa47f41188d4d2726085c6b540a182a6055405083f323fa35321f9c0a107020e340cb82311a8a04b410b85151aaa0fcc6b5cd5f09422d0a1f9c381071a065c1188d45025a085c1fb804901ae14548e8865f02a60554366874f0d124e4c38392731a820fcc98480209a830e042e186c31a8207ca497c65f125d02861fb812d0092035c28a91d10cbe173c1c68153070217242e185cd02aa35ac213842d27a235cc36491fd1b5a08c4986821701423c8c719892f8d9a1d3c344892f0e0d3c8e0aa873927720a1499e8d9281430094471889523da028407b81989ad704b406b80490a2a47447918d6b1ae5477e2508d7c9ad7054c0aa91df23fa35aa8efc04d07ee197c096838d0702065c014823100ee221c4459267126a477c6be86cd0e9e4e4c38392731ada42dc9b14f239e464aec1c0838d032e08c45a08381071a065c118812d01ae012428a91d102a605549638021147e1afc984c74d14914b8e32e8e34a58f0e041c6819704620fcc59f52bb825a035c024851523a20fdc2e7838d070217242e185cd273208c49868a27809a009432f934f00ee37a444386cd0e9e4e4c9338a26a3bf1ce425084cc9e473c8c4439267025a085c10780d707ee012428a91d10cbe477c9a793991bd21b343a79393144f1c1c9398dd5216e289a939c68902a60e042e1815503224a3401083f323ee1b0a8efc21702a605548fe8dda9e4704b410b80d7009214548e88f23009a012c6f981d11bb5388e6f481e71c4547460a981551af2474410b91fd1bc947466bc8d5b1c7638b48e8804d085a009403b8889112a392c9dd51d1809a10b4012815302aa47f46f2821700ee0aa4445862b250649dc25184bf2752366228ac04923a249cc6ad815502a6064401080411b6604bc6e5851523bd49d63c9877ea4e747440ed80d723ce113c1c0838707ce170c2e4862902a205fa92fcdaf027638628fbc793108547468fb815302aa47428efc13d1c8947760a98151007e4eaa53dc45514f547468fe81f6a16b35b46fe8df3126e3632730c26f272138061c0838707cd378e6f18deb167a09f45cf4deb84f609fc5a54de3966e2d8c1408b549bbf19fc93b40d781ae4eca6dbd25f013d350640f884281af0fdc06b8212925f0e042e1892e992300a40128d6a987b4b144214bef8fbe193a461c04d24ea1e22437c75126bd035e1c0838d0462063c0a9815523b901261fb838d02a60e040aa80d7009247f4118821280930fdc06b86cd0092109c096838d02a60e041c585cd02aa19a48fe823110de35146a68d57042e00b49de842b086a230c6aa8d59112e1a4c0b492d11a8e153472589b708f2193c1ff870d0f321dfa437c381071a05540a9804923fa08c406b8427025a10ec21c84331c7235d497180051c52061c10b93bd02d24b4445f8d950a9e26e458d8081008e42d46e140d782a605548fe80d70092109c096886f1a8a357c6a68d570e6a19d410b8657277a10ac21a88c323da35546ac928312e60a1435182471a9e42fc2a687f31ac521be0a98155087610e42198e391aea38fc0028e290e6a085c9de88c325060a141238df5032214540108dc300821a6e0978dae81af0124213812d07ee4e6434d843b086621bc6bb8d73091e035c700486f8ff21a7461e47f98b9e17242e185cd261a38cc71582170cae4ef43348423091e01041ff87350cea230c8f68dad0a2e4a0c4b98e35050a04bc35187ef047a091c6e08e37254637ca34dd3990092109c09683f71a8a357c6a687350cea085c32b93bd118647b4941897327721a8c6a3869b1aaa10bc6ac8669091e0ffc28b87fd1ac11d7604c8b368d370e341c3815501aa477c963404982a605548fe80488893034c4b742138cd221ba024c12d0e921d7409687f904261a741fb869b004a2fbc024844924e6378a224c449187b47440fb4bef8cf201344c180771bc64b7c4bc86a50ca219546f58455091e29ee28b83fe8d3735dc6a08c910d351d7609687f904261d746bb8d750e9636da3aec15502a647f409687f904262fbc024875d277a4d6c93988c71cc24b7c3a58a7b1c7d1d7609680050e96084c6f187f917de01243ae8443175d2fbe0128679009a49dc8518c3c8ebb04b43fc82130e562fbc6ef80250eba4e640248679130649dc61ec0050946289e8d88d8880931a742e785c90b86173498690a326b6012c02380491c6637cc6c98dc1187a0c640fe475d8ff204b41098ddf02a605543ae8a2724e7428c9ad804b008e39246fb93cf1b2d1d7609682130ff22fbc6ef869d0eba1daa911c093001526b6324870c8ebb1cac0a981550d2629ec96f89790d5647f43f989ad0eb929ee012931b00ee012c0248a7b1b764f3c6c14e61842e4ef485188c3008e01249418285047a29ec9c88d829bbf1cac6bb8db79b6e39846b586570052377c96f89790d4a19d433b84431afa1d742a692d09bbf01dc0248dde9cc336dc0a98155031e008401f8e019ace04bc6efca7b1ad136de0a9815523fa35025f7c213025a0fdc3a88c8117dd35066b58d73130701344c14bef82a605546bb8e4926b6289e8fe8de28d3746c4224812d071a0e041c3838b04e62d5c9d8869b239e42fc6ef854d066207341ab82311726))) (q (ReplayFast.packedGroup 6 0x351c0328633008a35746a280671aaa353c3438d4d033a4de445f46339aa218cc33887371abd19c636684a90d1218cc395865f001207546a380631a9601946a780671aaa00641c683810b8619c40f382310e0e35042138967246a358a338c6cd0d12197c0328d5126ea07cc338820f00c6352c0338d5500ca353c6a9895b119a4a0c11e93728ce30064366800d0702170c3838c3d035918ce254800903aa351c0338d5500ca353c34380631a9635146a880450b920e1c1c585cd132a085c6a681e71aa60cb417e86330e9e19c46ac85630a5a3392319cd4f1aa2357c1238632932b12a400481d51a8e018c6a580651a9e019c6aa8d51008a17242e689951abe1d3c3388d590ac614b45ed4671895200244aa842708c219c24cac24723de42724aac65f00320e2c2e6868918c519c66ab84a9001207546a380631a9601946a780671aaa35444b38f971ac6357c34588170e9e2552254c00903aa351c6a293531a8e01946a88d5b03f6351c0328d4f008a019c6aa8687036a233494184a91aba232c8f693bd1a9a19ac00681510ce221be107935d035919c66a380651a9e01140338d550d0e06d446692830e920a120eacd51001207546aa806d1a9e09141c380bd071a09b46a283810ce208dc6ae821b166d19c63388d51001207546aa806d1a9e09141c380bd071a09b4437874f0eb6357c6ab84a516b521be0ea8d550ce2111443786710cbe07546aa868d1aa200240368d4f048a01ac6a58387017a0e34136804507021b0c4ca8d5303ce20641ad82311ac60c1c62e4995848a352c17e81b1119a4a0c9b9486f8ce207546aa8d51001201b46a7824500d6352c1c380bd071a09b46a2838b042e35340f38d53065a0bf45a94671801207546aa8d5100da353c1228387017a0e341368d45008a05446ad867b25ee233494184a91aba19c43e593708ce31cac39a8d5f0d264d7a254c21b0e7e0a120eac009132a01a46a581c103aa26544378d5907d235140408009001a0e341c0838b09520734338842308aa101498e82370a320bbc0d644a9801201a46a58d451aa201140068d4d0952352451dc15302a24c4a254c02d042e061c06c800b117e4ef42548d5b03b6354a0eacd5709460754594499590de356405e8d51071a0e1c6a7826d048a05440be86271aae239e2518b5a90df15ac20480090b9217344738d4f00d2352c2b1852d10de3e4c6ab486f8012239c6a780691a9614b42b585c90b9a10242b18d451aa20e341c08995047a09246af886f046e357410d8c0f0186320a437c69510dd26564738d4f132a06f40044995801201a46a5852d0ad617242e684090ac62d7a473c409017a00240d7806f070e0e341368d51048a1a1c6a28081008a4d0465888d101a6128c255891b12e2355c6af88e7082e4c9c2928d630d2228ec6ad897d1ac208ec6a98809132928ee348875508ae4d7c65487431ab9239e2b584091a8a35441c683810b921734217840b1ab61d5434492c326be08dc6ae821b18be1f542b0409d9ad2054409b809d1aed238e0a98151004e32449d58d66809346445ab400987ee002410e804887e71904010421d8cd200dc22c821c80930024024838102a20e1c0ec81b2825b35d410b8004809346c402440a18b9e17242e185cd1ae6085c986404987020e349cc8231001204b4050804907e6085c4db81988a2b36641228df887e737541228d8885cf1b349bb4049825a02841c3838d04da01241c09399046200241f986471476085c1738dda87e700240ccc15302aa00dc01040a1870e0e341368009025a35b46b2824502a6055401b89bb00410126024812d071a0e1c8d8826d014235b46b284a3250d02861c691b107024e641188049001204b41fb8387071a09b4050815302aa00dc01083f3147e066455843f38b9205442e1845d0c5205f20ccc21701af128c6c440a182a6055401b933b0042192c0509375276228ec52d821723c903565d28b0b01322cfa050c3810716109c2158429180a379472285170a32085c7298db305e60b3451e409b871a0e1c7304049a36237d46ba8009025a0e340a98381070e05541368d95048a26ec01080350462001410b8b36801304b41c6838702aa035c28a80091c52026c71f804904de37d406a82471b2a12ac5ad404981ae00246ab8515025a01248e8815302aa06440ed925f0082008204dc3f70d9a04b402480d70a2a47443a786890e520e341c3939507ee04b402480d70a2a47441c6838101360744118409b8e9e1b3432f939324e61c1a041c68724ed002605083f31ad6020c25f84bb025a035c23c80490a2a47441fb85cf071a054c1c085c9070e170c2e6815523fa08c49c991df23324c3471982171e46129447188e71b2622548f692df01aa066403b826f0012064404d802101ee01046d651998b9e17242e185cd02aa013425084a31bd2367410b80d500ee08f48cc51dfa3be35ca6b5c15302aa47f4648408387e614540418d73085a04b406b80a108f20fdc02491d10cbe0e042e192770ce619fc34386831afa35b46c086cd0e9e0644513d2350e09020e1f98025025a035c0508479009214548e883f7071a054c1c0815102aa47f41189393144e020c39c84c71bd238cc02692770c560aa2513c479272605540a991fd0cbe173c2e485c30b9a289c9868e33042e3c8c6b588e30d7e4f448f683ff2412) (q (ReplayFast.packedGroup 6 0xf424892a083330e341c0815102aa02cc05b803b046504360658e3d1126032c71e810d1aba112c718804d1af60fdc0eb8dfb0d0e46c46cd819923223e4a0ccc199021a35720ccc3f70862391c36481ed02970fe46da410d871a0e040a8815503d207bc0048233006202c2065c15302aa04346bd80cb1b3600f40a581b11c62128c10881990456008455881ef141108ae0a58211045607bc727422b829601746e6805f1bf608440658d9b036238c4251842b269207ac7104199829608ac03c81988457032c6cd81b11c62128c4ea4211821a35ec115838d070218ca0d8c10d1af600f40a5844700c24cec210414b821a35ec01e80cb1b3608ac6f38d43029635740148047036208445208dfb09a638843e2807725ba2224443824d1cae47b40698e4f0eae4d843e186591cb2204472e44d383623574399843909a51cce0868d7b007a08445208dfb1aba06c40658d9b008e08ac6f380291a86052c03b824d09a707b472742119aba38c421680cb1b36128c0d8822b1bce00a493b86790d0e393c0eb8dfa836335743998155021a35ec01e8151071a08ac1c08233017211e46f38e0d0196366c02380291a86052c1c380771112221c44591ed01a64a0c49a89031c621d342698a411bf609b497b9341048a393c31581b1050e0a14222819f05460e541df821117e623fc2ed88a702b929060a98155032201b401049038456379c0148e0d0196366c0238077111624d40aa810d1af600f40a8838d070208cc05c847909463e0a065c0cb236201946fd89031c1a245c718868700b246c402d8d5d085a395c250925101a1032e0868d7b1206383412e815500ce0a2c0654903845604346bd838d070209e4319c23304bb05440aa803d016108ae0a9815523fa04346bd803b02a205541158dcd14822afa115c9031c6209746fd810d1af60e341c386331b36128c1158e0d04da4a1a115c03b02a205541154abf9c1a08ae11580b08c67016c6ae825d1bf6240c7188687008a18cc0868d7b157e4de44434abf808a01dc01381371b6a4c5c7234a41920638c4319825d1bf6018c24f8d9a920701ac03380611aba01144814985826e391a481cd9b1b9a18cc12e8dfb021a35ec01d89031c9e04d471081df1c1a09144b7874b119a234494192df050a01dc1078027210a0b7c6da49039b9a366c6fd838d070e0e2c22281e303ce38341368e21065a091417e8c968c6718cc3e2cd5d0e6710e421b91d11c9e391c6e684a98d9212a2319d39900c238c421581e91c9d09769cc805f00d2357412e8dcc895304bc6da425d839a12a2086c091021a366c399863304ba37ea399c7c50972173c2e180910936109c8f846338f8a1ccc6ae810d1b3602444818e4f0c66078c1fb463380c6079c31949038e663574012804b00ee221c93380d30f8a04346cd815302aa19ec3e391fd00ce018c71892cb1b991f163998d5d004a04346a1814b1bce1f1472784390cae240c6fd804b269601dc8518984920704346cd809104bb055403283f704ba032a3e2c10d1b3602443e28dfb03ae019400447c58f8a0e3404883810472240a3e2c6630e66357425c85cf0b86024424d85c907161734213842d086e300c20192251c62391c8c1800d00261a343e285172429240e3998d5d009600940868d9b0972173c2e180910936054403b888701a6499c06a844508b638c47238687211e422420b81b505ee3734292823d1f7d1cce0868d6b1b35043625c85cf0b86024424d810d1aba1ccc2518e3100c200dc0cc84470c82100a399c10d1aba12e42e785c30122126c1c6838102a217242e6873300c201747188dcd18c608e48f8845d0ac6240c7234a098856393a399c10d1aba12e42e785c30122126c048838d02a60e040a88155033247f45048abf04720264520410d8972173c2e1809109360e341c081510e660434004823700da3984718410d8e66011c0868e570396075c6f38c831c9d04368cc8e210e660094048815302a2300c0e581d72636379c72788890cae47b40cf936124ae0aec72c8db500821484086519983a61cce6fd8047010202447918e5718064c6c9458732980712e42e785c30936109c2168439086e38c47278e470cc60b2c912800d07ee4b443ab85930cb11cce04080471bf6300c6e68189004a4c6c444888724ce002c85b82451c62383439987c725b218d4727887701b236d425c85cf0b86024424d866300820b2a399c02505fa38840f68e4f03be379c3a38732980737ec02391d12636221c93390b71c62300c06987c705ee4662601c67b0d0a393c72e8445180547462168439086e38c472789ab1c8d4666443926702a642dc718806b02453e4e93d931a9e47093c34084a523a9002e0c4854501a606d40d880c50c6a04740054733887219ec3994e618946318a632c42d18c936b69bd821f1bad35ae02d91b09a9b381c71f909d1be9352670384a11c09351670584331c0935066cc842b1b25339662f8cb1894a128c7194c838872195c9a54c63961e2d0c04c8bb498bf173c2e485c30b9a36546ce84a11b2531762bc81191b8d073e21581ce987b05440bd4c0f9042210a51fc15102f926569de93c7050919c6216934e8c673734254c1351c41075600481d51a8e01946a780631a9612a433881e71aa60bf46a28d510c66357410d8381071a08dc1c58387065a2cea338c00903aa) (ReplayFast.packedGroup 6 0x363c33c80470cd61c443668715251a0a247c747c5801201a402384a309561c546e18dcf0d9a1a540e247158cf201140d780470cd600641c085c312ba134438a87f90f8a392472686cd0ea2123c51347f9835e1c540238e3f1c861b3497692051c811f160068423008d112633c8433008e35946b48449110e499c20a84d1094635dc2118d74889335a448181351ae106c633c8433001201140068047071a0e1c13681b1004a35bc6b28d6d12de263424f88d11afa35d448d86cd0ea2108c20b814b1aee14ac6c041b180e2002403786790866011403b888701a6499c20b85250362481c6c641b1886619e4004804500ee221c93384170a4a034c1c3838d04da01c403781b1240e37ba0d8c679086649dc25180470b920e1c97b90b51bea1b343a881b088830024022800d008e382c6bc8d99004a1a6c03b888701a611046e580691bf21a1c4b44441808e382c6cc8d790012003434d89371ca21b34022802500ee221c933807b0cd6027c038811112ba01bc72a8695251a1dcc7298441047a4d7c3a88e3b039a128c3e68e1f10022f2a220c047001a1a6c49b8e510d2a1b34022802500ee221c2a28081018e128c71d81c58ea2035e0de872880f7027c0048045008e0e341c38c91042601dc44491ed01ae01ec0de826c81af38b470280a112b2376a03dc00900e207dc0e280451922011c04f821300ee221c93387c50cf249dc03d84491306110485187351af901ee03880470d9a1ca439587511306035c03d47c5801201c40fb81c500d201146488047013e084c03b888724ce00647058de51af236646e582a9126e257432e8e511caa49e47294213a52200240068d45042610cc34dc675085a38ea109c4271c5a35cc21c843b1c52084c3fc4675886610c42118e448893362484f8de8888335147028d8f1c16383c33a84ab24ed027e004807100da027c0fb441b8882380a1fcc681213a06d41278d8e813f011c04f84410f85027e038800900da07ec1c38067071a09b4035800d0f8a027c213804707f210e421d8dc3180a38e428c869a87f3372c8ee812f1b65027e033806b00da011404f8d791b9636646fc851507f1027e006804500da01ac033800b013e4ec458e8b5716b6106c5af84490232360a224c903094a221c2248dfc801736546e18d751bea240c0128081048a002a04fc019008e1b3433586930c9e019c035806d008a1d2c04f8d8d1b06359433d802500ee221c96f80d312f24ba43528da1051319543b98d9e813f1d2c0368045001a240c444888711162254069928325ee35b40128081008e19ac006815110de05442e485c3013e0a2423c83d723e206042218628920701dc98d88e28f8b0024033806d00d600640238def1b1e382c6b78dbd1c0e19ec012843925ba4c6c707888725be1b3434980d312f24ba470992ed257a38423e1c48f23e11cce6fa82451b291b1685a8dee89a71d4c34a825f26bd12a634a935e87e704cc70d42df89264a82126c15302aa0fca108c15302aa192c01041b190a2052e3488728823b00cc08340f3884e01da065c23d09a5011e0658e3d0362032c71e804708b2357422a8e4701e604f46da40f381e6379c02180cb1c7a011c22c8d5d08aa391c0a981510282041416f8e2081e703cc6da8041019638f402384591aba00940798db508ae393c32b84411c621154723842702a2047472c897d12e64ab48f68dcd0d8a067a08ec0f31b6a054c0a88521020d03ce0658e3d008e11646ae845518fd011e02380f30296366c033805b00c604720a5c2111bf603cc023800d019638f41c68381070e0e2c05e824d1b9a01740358d5d1c6210cc2188e4f1c8e224c364931d1b6a39642548de704720bcc0a582cd03da3834136824526f6316a254c6c911260e341c0838b03c6079c11b82ef210909360798047019638f41268061190238c4723842f0272393c0f88e20849b3574023800d025e04dc6da8a3b1c8d06c60d88d7a842303cc023806d00be01a408ece311aba373421984311c9e12a472340f3808e03cc0368e3107d201a46e680651b3608446ae8045019638f40d88d7b004a4c6c0408b25139222240e08877023a2e02079c2111aba011c1268d9b00c603ca126cdfb042235740238045019638f41268dcd00d638c434381b11af6009498d9277164a221c06184d381a606d2126c24d1bf50fe6012931b0102002e0058886849b08446ae8047008a032c71e81b11af6009498d8081110e46440054211808e032c71e85c90b9a018402e8c811c6237347238563021b14b45d540f39b9a03cc4c24047821a3574023807c821b36940aa8153008e00840c88dfb021a393c1c68387017a272c2198e310ff6395c13b824f1375011e1088d7b02aa054c8fe8de7021a393c0a88037008235746da824d07fa46c46cd80470876391c079c0cb1afd011e0238081005a061c98d89cd16162ea444480f310ed09360aa815323fa043472780371aba0e341088381047235ec0a8824d1c6210cc06a424d808236d401b8d5d071a08441c0815502a647f411c8de71af60434727815107161fec72b867501aa10ec723824d0cda396417982cd07ef2c1459c809916dd09360aa815323fa379c0868e4f008236d432b82111af600b40658e3d14f63964166819f23da25cc31384e30e564c42115c66d14f5084606581b11c79075e48892648363)))) (q (q (ReplayFast.packedGroup 6 0x7449c18077110e499c04e8c5f19ca427c71f409d809a01dc023815102aa19d4107809c85130e341c3826f01a21124204927718be33941708df48507020c023807b0cbe1b343a7828309321c12141c04701061a6c0a8815501661c0c0584083808e01ec004801901061b34344828905050aa6366828885070024023807b0106035c032865f0d121b343a7804d00ee222c941888701a6027c1c683810e0e083c1188729047a0a0c44e81e707b237c206bc6890d9a1d3c1c6838724c21a243a786cd01ae0022041c441009a01dc44380d30012027c03d80830d0601a4230862b0cfe35f46e782a9026a388a230c04d00ee221c93385cf0b92170c2e69277082e15146ce8dcf094614b471f84611c91151625084ab1b2a360c230852d1b2d020e0268077110e499c069800900ca018c0418449082e1514250909d1bea36ec230852d1bed15160268077110e499c00480650892105c03180d31bfa234c6e744498cfe1a1c6fe4441809a01dc44380d30012027c03d8047089e2034224806500c63534220926701a601346fe8dcf0d0e1512224c40900121a0c2248c5f174d1a0e20486c527622272041c08324ee19fc6fe444f8032197c366874f0d12193c36182878b920e1c924409f8d3601ec023844f1c0a1f144068e071112027c3418e0f11c6002444a828691c7011c44488e48d07011c04f880d0d36113c70287c50cfe1a0a44ac68b0032197c366874f0c9e1f34361409f804a027c6b7488980f6116c44446839a9249da143ce130d06013403b9277110e128c9338d8f00c60a1a444c80d1c0e011c34d844f1c0a1f1403d865f070217242e18e0910de00246b78019004a4d3c4618e0f1c261b343a786890c9e4bb470892350c521ffc38283ef0fbe1f347c3486f808e1a6c065480d808e1a6c03d87f988ae380a3e2c427085a433a227c69b008e113c3e28e09086e106c70347c5889e109c3e280671b1e01ac6de869b148237bc025807b0d1a011c0a9815112aa383c9968d6f010204bc7918da91c0e041c50d859308391c56411822f03e5113e3e280671b1e1a6c5208def009601ec02387151c12113c4aa8e0f25a635bc04f92dc8e2b1f1403587148f8b01ec023932d00111c5609b8dbc8d37003401e80088ceb222444391ed24ce1054315867f24ca37a2220c4a11bbd0b8602581af00ee221c0699267213a353485b8e32842703ec07c8b04838b109c47241b1831e00ec010409f82a2055404f407b80f6011c06cc03d01971264950409f804600a46eb8499045e02e204ec499017101ee9d9809f0012003402380d900f6084c33a84411c5901ee03d81b1008e1b34004806300ca027c02280cb013a35cc6f98dc1004a01dc44380d325ca4ba411e814b1c6d02760048045013e01ec0328063008e1b340d880d90196003404e802500ee221c0699267038a4ed46dd41c58cf2011c366895d09a20714972823d0296108c72641c5808e108c6fb40cb9c5a35e46fc8dcb004a1a1c4b380771caa221c065814a81b306c402386cd001201ec0318065013e1a6c06c81c51c5a37e46e58967029639520e2c09f00f61a6c0048063008a00340e288d125be246c03b8025004e35cc6b48d67147619e42688d76838b027c03d81b10d36036402386cd0012018c032935f029607146f98dc125d238da0e2c00900f6018c0328045001a0714170802500ee221c93382870e9637d46e189671c850a1e6de895d1c250366004806300ca011411e80d91c5a37cc714828725c90366004804507d203646bc8df9004a1a1c94c40d98012011403881510e2a0a1c9728def1ada36ec851874b004a37544f28b1500ee07ec443888b23ba4a0c6d3828501b2488a143c009008a054446688d125064b7c03b80251ade05ec3a583d7050d1c566ba8df5004a4eb4972469b98ca38ec2198e288363011c366800900f6018c032809f008a003434d81b1001201ec032801900e2011c327866b03ed1a6e02387510e561a441708e2d1ae637cc6e08e291c6e009421c93ad25d10b8602381c5004a0b8434d8df91b96259c72a42e18ce610cc4c18077110e4b7c93389790d561a943f5865505c236ec6e189a51ba50b86339895d09a237b47268e63026a145c71382e1256907166bc8d691ada360421989668363002403d8063001a06c40128d69026a238c6b841b18012011404f807b00ca018c39580470ea206c400681c50d3637e49cb8dca8a8b4b2c84741c58e5600240318065008a17241c384330cf201dc44392df01a6499c4bc84170d4a214432a87731bfe374408d92d8836338b46b98df31b8238a4012843900ee221c96f80d312f24ba43558e370ffa1dcc71a407b813e0024022804700f606c47168e051b2635cc04084412636221c96f80d30a8a25e497b8df3038a031c11e82491c661a549af87510e290a261c085c3246a280a0e2cd931c0a35cc02384412636221c06992f71be64b7c4bc8009008a003414486cd0d2a071438ace051c521d2c35581cd10123852224d191037a2d5a220c439088238a2144cd731b26011c7198cb11c52110496982892169110621387c285131cd4023931b25be25e43558423039a38ac4068e148363011c03d809f001201140068441086619e40d880690892009403b9277110e4b7c93389790f8a360c2688d970512108c62f4289808a01a46c1895d1b42) (q (ReplayFast.packedGroup 6 0x4ac217cc11723090b8691d817285bf181c08c817285970a548d283e6810b0f4404242a988da17742dd42898f462102143c3af08a62242142c5e702b9019603292a485071c0c91b42498c22060a108c3d50e46213a0e8c60910a221341de87110a1205d20e2c7d311f906c61ba83bf03620f6a0d9c3bf04f608041ed837903630be41284155807608bc0d6412d890e12542e8410d8cce06da06cc30f06de0c3206bc3d501a1032e071899e81430104841409f8232046c614409d82a605540d8409b859a067a041c29d02f501de0068420808b49f40da402b8d162152005c047001601dc0ea809d00564cb46aa402b813a01dc005809b1aae01146a3802b1ab235440ea804702a617242e681550812128c214849f1a9e064401e88e5004201a46a585630a5a312c35f81c1037a020c64c409d80ee002c04d802b03aa011c04e846911c9027600580770136355c6ad8d510e9601146a381d5008e05440aa809d1482353c12292f7119a126494180b9041e0a1204ec03d03a9026e0058077008e075401e82de810708f412482451abe12a46a74045801601dc0ea80470106003416f800b00ee020c0338d55005635640318d4b0a5a01946a786870b9217342b180451aa2170c6ab84291f2e42244b38d5f123a246c6b18ddd12f21a44847895b05ee354c96486291ac2185c4be87ff1a2e356c3608d368107002c03b929f03a901de06c804700ee032c004407780f200ac023838d0b920e1c2e680830012018402f805b00ba09b42b18077013a027c7058e051b7a382404d810c813f00ac0418009070e017c1c6805b04da027403b80610b92173402e8563008e145404d927f1b7609146c1409b843a026c21584351c55027603085c90b9a01742b18b5716be317458e40778106002403085c90b9a00ac02e8563008e113c04e81e900ed02761c3805f071a016c13680611c0a37bc224809c80ef0024030805b070e017c1c6826d276207145ab8b5f16b6102c050402b80ee00ac0308451036500ae01580778016027c06b402b813e06cc64080d900ee027c02383810716017c02d812d005637cc7148d9325ee09143a588cd25060a1433492eb24de239410780a10a3206b40f282ee8057027c03b8c81025a0e1c02f805b0b92173c02e8019008e170c1c585cd005636546c68d8308563e5c4b38d9d1b421b34348866925d6193c6cf922b0fbe1f843fe8cd68057027c03b8c81025a0e1c02f838d00b609b402e804500920fa4023842b1bea370c334926f11ca062497b85191aea232c0158dae825b016c7028e071b1e10ac9854077990201dc716800b1ab6382c04f838d070e38ec0d9805f00b604b46a0826d0a2a239a0d9d36b0011027e22e809e825b017c02d8df9093e366206cc00d0062002204fc00b008e03640ea409b8e66381a03bc45b008e197c2e4838700ee026c34786c3102e214204dc077008e197c04d8689089e24bc3618009045e208c9b581f2813701dc023865f00160e341c3826f0136027c0d9805b2762020c09681c5871a0e0459b81e9046104b60f48b5b16c62d5c2618c81025906ce00580d7808e23940ea409f8512011a04dc38d070e09bc1c585cd1aa238147078def08920274004809b0062363c108933b0956093c3618a5b2439027670280591c1e016c02e8d8f07f236f4255824f11a24da46094077808e0a24023800d00ee05440aa80b100f71bec0594077801607541c3838102a207c40d9400b808e0e340a98381070e0e2c2e6815500f61a6c04f800b084e01dc143828303221a3c154809d038a1d6c9228c050d9200849a8851700ca1dfc139881701ae07440ed824905d60f9c6c88c5f266d0716023800b00f60a0c04f8381070e07440ed83e7059606f40e292911bc50b2e21382888553109c227828991ca0022141c04700f61a6c0058077050e109c32f807105061d3c344844f125e1b0c38a80088507011c34d800b00ee01ec1438289013e02741238282851337cc21684231be90a1e3fc93d08507011c34d800b00ee02741c6838704de320406bc0d116b6339462f84ab1c510276719842d086238fc2118e4880ef002c213809f0d3601ec023838d0b920e1c2e6868d14820274004806b00ce09b403b93b1101a10745ad80d7050615941438e3f086e3922143c387071a09b41c58287065a2d4c14484a51b860bf470c42899b060bf46c8428783ce20649488b65166e04b42c584a51b2d0a0e2e483870a9a215206bcdf51b1a12946fe409d8016109c041c8e5008d002e023807b0d361fe4437800a80ef1a34689400b8106027c34d804700f6197c004800b05060b2c34d809f010600240058283008a0064023807b0cbe35cc0128077110e034c06b80651be6427471986cd0e9e1a2404e40d7871a0e1c6c980d71c6633941399080801701147148a4100d6019c6e1800b026a3862141c4790012006404f869b008e01ec32f838d070e0a24141868d1482019c1368b5727621b343a7864f050e1962141c009008a020c04f807b008e35cc227802500ee221c44580d3126a0a0a144c47900120114041809f00f6111422d8d731c56009403b888b126a1d3480f4283808a38cc39c909d099a37cc0328ce4810701ec0418025004e21bc6488d670d92079c6bb81411ae10276154870481071a6c023808305be0a0c041804d0812027c34d807b0512) (ReplayFast.packedGroup 6 0xed449b4e618fba049272ec3ad1bdf0f2c6f74e598546363a72bc3ad1b49394627785d09c9f1f3c27785609c9b1e044124e499afe4daa723c23f0611390e07d92529c8322dc47a8c029c7f08041cd88709c7b1bec3ed4c0385460cf46014e3b873e20ea71cc8eb05a138de19e82d09c6b003c8154e33815205aa3bbc777111102b60d280ac9c630edc8fb4e298676230a711c3b7071d38861ad832e9c37069c11a4e1988e6052a489c33b1225385633687b89c27069c0fa4e1184621b3433587049b1f0e746c7815a9c1f1bb437f886e819f006c00b80ce9bd31f546f44e0d867a0c2a705c8a908e1381e8da8470859f0e3c0cb82a1073a03dc1678470815b02b41184e03879e376a6cfc39d02b646d46cf4dff8efa13c415c4dfd851606ec1e891aa9ae735cc0f942b7856e0e3a6fdc01b002202ca6fcc01b016537de1d48dde85070edc1414df5a342056a6f9c18f032207d26f7c35907cd36962f993b686eb0dd41508da49b1f03f46c74ded852e0ea46de4de98b264bba6f3c6f7107d36ce1f48db29bcb007400980b09b9f17dc6e74da983ea36a40fd4ddf879a0a446edc36307cd37461d688429b9f1bf46e6c79f107d0aae2fb923710861bac37e82aa9b7b0f2c6dac35707cd280e3d0883e889f4074501844e9b67016498385449b5f35b44554da9806a47aa6d2c32f035e094a6d0c59f105d36660d781f686e30f0c1ed425b856a1e54276425984b6022a12ac25906e20952489cd991225367e07e91629b3b1e943ca88889b37179c2384d99a6460f6a6cbc7a5105d056e1ce85e101fa056a6cac03302091c861e38720859f22ac47682ce9b27005c082498b8242181c185898b02e5364614a91ca9b1f46d41684d8d8f4a193a4d1c5e7074a268c1424d89803a004c05948898e4a22226c0c00d020d35fe00a800d016935f61e691b69af74b3c9314c53877e0f6a4b4c9690236045c62946498c92190c3f44d798d321fa26bbd0ef2116087c79b4d7584e64e0c137405b80b64a7a131c2632565341e0d7831094370ecc77c48919122286c68345f18be247ea080c5f90762040215ec7c1057935ce360807c9ae322dc6b6c8a5028935ae1e990bc9ad30bac33782ee9acf1af44134d6584023532681c6070ae2340a6b0c5e30dba20ea6afc9730d450de645d83789abb07d40fe805f239d355e2c9918a9aa71f5c1984d4f8d7620ba6a6c71304ad352614e8d449a8f1af43b649a39162268a6a2c3cf07cd304e38d8c1280571a240154d438f82350627382e18c0e0b8269ec203051608ca69cc5e11a7134ee2f083971a7303e40ad4057875e0a5c1ae83e703460d7414b83af00ad34de07c92529a2f0f3414683e69a270e948ca43019f320c047b84d0589de1f3c3cb89669a07139c1704ce58c1e4d62671c2ad0659335e8218835207d268e4d1883a99633b0441a8ebc80f701ec1184c9b80ba048a64bc5e7084603e464b4c9989ea174264bc89f24a50b6616c838e992323c44534c85855a1f5c19741ab83560a1a641c267114531fe4c5831088331c4c20c405787060e141758057233d1a9e21386a698cb07f40fa8c6380be4a9247dc05f11f5317e054823098bb15c48ce4c03822e0c2a575c0af1805222e2fa888a912322445754c5ba52a1e42625c2af05d930961d98abe98271b9c9994c0383460a6411a4bf38fae4afc4214bab8f46127a4f2c7a713c92c1637c8f9095d734f44328d3a957f1bdc91b4a7b8d8220ba52dc19512a929062de8c8491b7081c1c74251829e461c46d825111fd088636f8201044124de057893694771af414c81a303e9289e0a982af232d286e68188571a09040608092a69413088c501c8d9115906ce45c91871176237448581b293cb06a4178416782ce02bc92649cb8f660bba4e4c0ff02020082181c3d3055a1aec4ad87bd0fae0c0c38d928d065d2696304924e931b18ec9c0498580724dfa4c0c1a305e125f61c4837f071a24ba4b7c48f08d125a667181191849259e158877e92bb2bac327495b85621e5c915495988aa126a4aac2af00410c0e3d3882684af3e2c1e4825684a30944181816e926f17e40b54935812205aa437c7e510dd10960068037084a11a2497d1a9214e0e3a47ec3c111f924460d780d892071aec3b548fd877e326a473c2b1071d238e31f863b0fd10b561d782d491a701a44c048c3a3120f6a44ec03d080d22563bc864e85ab08cc16a838e9123216c42f8d389117040c0b548898e4e193a437c7e10c9d203610393328fb70ed405782368f8b1c94999473392160f6a154c8bd05511c86090860702e51c7616c82388d8b1f443ed864e8d371a6c3624715834607f2381c361105d1b1614987648d371c74390864e85970f34165468387424be233ac431118516662158598861b19b4186409b8cba026a0b8c60702e111c61ce84708c570ebc448406380c604922e7c051268106fe14581be8b9b0e84227428987660a22142c3a50509151602c889c8a2b1a4c9df44cd8082421a0aac66b02a9032e16d80ca814319b405044a9875a45c224fc5fb24b5118622f90c080db01b485f404380864212229c3cf247a485c42841bf87aa1c9c0df91aa889f17949ab44498bca4e249ab4441a3e2239411841c18382016c0fb44238bbe03e41d2815a87f306ec959412b8c1a04aa187c5eb09ae18a2186c3ff0bf2))) (q (ReplayFast.packedGroup 6 0x232c8f6819b24ca0aec0178f111b264e720b4c4d709b247c2028c755008a135c05b84d9069e4cd47384045869e135c05b87510eb21364395861b042a075402280511cca05a426840519ce6194c02884d19cda10bc3138e6e80a31a4c3fd92f1083a0054734922d048a49cc79b88071cdd01161a784d7016e1d4410a8e730ca6186c26c872b008a39b40b492f11cca01447344045869e135c05b8751042a39cc329861b0e5619e40228e6500a2014c73486271cde201c350897124ce105c26893270a4a399c73a832b024d01161a784d7016e1d4410a8e730ca61cac9a98045240639a2022c0590089085626c9335042908ae10c9264842b2fc426c887509ae02dc1a7861b0ea21cac10a822b006e100c3368c750ca23d747a78f350ffa19e463bd2e725ed31d6329887518ee3cbc33d92f701a625c4351880718e931de33c842f18eb00dc201866d0c4e3cc47aa92f70ffa4b9a115ceff1e0a10bc78091f1006e08ac20086211dfa20fc783859d043220d43fe8c92842b135c05b84d909721cac63a865718ee19ec02886a51e0a25cc10c91ed042931de32b8f351e5e086433c8f89042931d626b84d918ea47c47944c758e56194c63b8f2f1dfe01460288c7498ef194c26c872b0cf231dc77e80350d4a25c4933862724c63c042688efa98ef19e432984d90e56014c63a8f1b006a189c63b93211e6131de31392631e6213447894c75848a01125f8c4d921ad085663a8bf118ee066c932846d0bca0e74017821508fd245610c8f248c371d443ac84d709b21cac7358f3f0ca6186c86b8f2c8c37186c93b88751e7219ec79d88070d4225c493384d11e2a498c00889149e77017478a86271e76201c97f84d08c3721d479c8d6f085e3cec01b861b0c4201f420080150a0e48b42e8434f89b2135c3aa834f0eb201c48f881f69e6f188403f4f0b8cda462a784c929116217321a7c4d7016e1d543a8875909b24bc47a8834f1e723d3c3138f4b08763c240a08f449e132cfc0e682191e410d3e26c84d70eb21d443aa80b70e563d4433c84331e123cfc32986a512e2499c79b9277069e1494026932709a204f47a18f151e160c6c03491fe9e6f3cdc0a092769e13136426b87590ea21d5405b8f091ea1480e13480d09e1310cc3958983167e2e9493c81cd1e52480c371802717663c242f693a1107d49e603891f103f93d469788f591e9a49e493d81cd1e8e189c0a08f50a4f73cf47938219167d49e621886271ea149de3138f3aa4e719ec351897101a6173c2a28e6502d239b2930c6890d2a07da18bc811062d011633d8044a4bf0f0c1c982a307b6092c485525b81f236bc69c4d658186359277cc3b30bda3be2725c3cf10a1233608b924f067a35c22acc5590939225e2e78e4b112e2332063c081049e031a3eec7dd0245251e4a3853ea4a30e9c8f283e69b03005c6c0471789ba18a20acc1592376186233ec67d0e2d49362ea85ff268a494a924c5ef02d5462e2f4858f231548ee689936702e54876238936705bd472e1d68abea36f176c2ea8b11239646dc58a921d162e395c4348b08a4470f54427521d8bb646dc4318b14a42f1a3420e51b78bb6472c2ea8b11236e1bdc5018b170ba645344338b08a42b1bac9995209818614226a6c0c31a99481e2cb817c990b0d54642430386aa0c0a51dc3611475073e02981ce9f070edc7c147c584161f1204dc02f013548161ce93148a2b01ac28a51fd871a002c36d8381046d245602c891488930e8422442b782a60ada0d5c661035547ee17693a105d546d633191b4a3ef19b420351ef87860b7a8c1d1831639227624c889ca3cb0e0c1bd82eca3bf006c00880b4a3bb039408351b1831e46c28eac5fb108d47461f8864ea39717642ed8b1891170ec444551b78bb6175c58651b5807a10128d8c1930465469636d800aa343175c2ea8bb6a33b47c41ff92310cda0bc28ccc66725e61c3264cc66308090abe1578c98935b18fc4d64c998562326252dc3b114b60bbc176818f1391465e8cb8b1aa2a3063c8a8519795fe1734593519584f62d5a8c2c63b2609460e5a9872116bd45c63d882eca16717642eb8bc08a27162485942c18a260b028b1ccf118e217346005151832207ca867c8a90b993b7689a915108663b72860c66907fd2276334889ca17f0e0c1bd82f2a17b22cc0b94d8b855a362a85bc66d0f65427e84f8b22a16b2d6413d8b40a14f461c9274955876205448d48955071d428e2bf8bcea13f2c6c13d8b1ca13b3cec10f9090a1133acc75c813b1fd1421e1778773139735a44e55085a0763ae40978fe89d6743ac759813d1fc5420e1ca8399169d14d62ff85349b1b0d145bf424b8792053c12547958f2a3632501c5f31405113e04c86e1089d42061e482de9cbf127c72f8f90a08717cc9238842a057051445088a311e222a418583691a71407e2bd901d823235c416f4d8f8f0e363a125d18711e223fc0b7824b06113efe3df871110993e9629990209f33197c33388269b6b0eac6da4f978bf648d2720c3c71c813e4e7c98fa5100e3e8a7c9c80b255d3e3e1ab835d0571317e33581ac93cb1ac4416454780360acc2a3432386c227920d2c1a518bd039e19180e692270efc4894f87801e00340664895912a17427c1c6ff0f3e21027b8d091100e424a073c0e71e471dec15c4e638546262e1e3898a926f) (q (ReplayFast.packedGroup 6 0x18a496587d502462094225856686ef08fc30592130b2e05ec1bb862909d60544305864b0c8e006400e842109aa03721bbc5970c16006400f87190fba232211fc9bf138a02cc4f7860d25960d1c1cf883113ba26cc4e0814f07860b7c08c82a310be22d445b918710e2279c47a890b23020c241ed823f137509862f4859d0c5102ce05985a1002616743208404816702cc9348f91093e0ee40a889bf0bda004c00f810b02f205ac4ec89c513661e042f68efd068e03ec1c980910db6192c00e84b90c3e124c23b85d109ca053c4e889d50bba11b43048481273624941bb8260865f004c00e894b157e02d2059c9bf0026007c08289b313fa26bc4ec839d0326065407e80b31b6205ec1d68f348167287c2f68d390b0615c4453918702f60eb425489dd0c1618a4059832f156102ce0bd864b0c82064c0c784d509b21c2411880b307be0b1c8d4432f8c123e2c92789bb13820d6419749fd8bda1e842919339144627f2535c4d50c5127f62f6864100261e8429189fd0b8a100c533c4d90c51288e2478a02943f004c00e80b1050636224fec64b0c82369450183b70e1102ce0098193031e00740bd80b307ca08c24fcc49f07b205ea2cfc60f1bd10fce0c981951e690b1e0c880130032007c0a892b3020a398409189fd058e287c4fc81171b7e36ec6d182ff027604fc07c8dd31a96371c53981c91902205c2cf8dc11b86372c2158a6a858f007c00c8e61024606440c782c71be237646df8dab060e0b347138e2510260fca163c191031e288c1638db905fa3752511cda705fa368a4fec01f00323984091801302a24acc0828a2313fa299c07b8dab1b4604e408c8db1240e2a1a730c3870322006400f81951cc14ace009801f032a063c17682eb0f52041a197c1910032007c0ca83d1065e4aca989c151077246a2988ca4d261b28f43c28a50a61728f407b89f4a53318348c04e61865a0cbe730832e9c1b0a8c70646d98fa61f349708a028b8f0cec73145c18dca170442985bd0b8e21141bf86d88b830dec1c288450b821b6290fc86f243d39663f192dc85670cec72c427387a2080c1398151076a0e3c15982b52532028c0548020a61312fc36553078e462152265c4cb175e13145d344cb899613045e44dad80161b6c6d65305a60a3a6c824813b1f8d4c169828e8b026a3fba982c131025e3b1a49fc93f11ed4bfe59484bd164d4bf65f084bd17914be600a800d01654bd66d78d12a31f048419f87c1078e463a6a1c56f1a85485641885df1201082e1059214a5e73e2c13d88c2a5d3490c42852e58e2249025f7c7e317dd4a66101826d234e4a6411852e38c1a392a44cc8990a454b76307884c9ae335c40b952d98766210a904c60d0bda214492188529a0748247c5489f8bc203f444f41d78232340a014c0290096075c3e352d3908616f42e1885123520712966c3b71c623e0c42286ed0c9d490e3489242a5971f5c095406780ce107a964c6cd0d26193a963d2590a3a1eea961c5a10d76209295ecda514060df41bd922b109e1c7c97052bb8d7a1daa95cc4e70bfe14da464c60b119142f630190bd0c314ac66c587e8908f00f444e84070cda211a044c6cf011211da957c4210c8611da956c44b001a4bd2940c60f0faa2132029c42b2502014a954c6770caa4ae2953c51925514a8601b8400932b085c4ca52998cd606da04ec09d00114a5600892cca52324f4492528b8c1a2132943d2550b494a0e1e98852a41b0d44906527f879a0a348d5527d853a36f293dc3a11a7149e635d882c9bb70eb46ed5277879e213a939c29d0ed548ce3869232a4e3230c8f741598b020562928c3ab1bbd48b60989120a3ff180c30c51c7852e1c528dec3a104360572227c3a1089d46ee37086829cdb0a3473650d782763f2279fc3a71e7d42e607d85d524a53e260618f769ebf1c44256496590fe259430c48b391663e2a7aec6bf00f93d6e30785629eab03ec4664f518c3246ec90248b3916618627a6c3a71c053d161d58e03853a380a7a1c3c924393cfe1af83e69e7b0d446d94f3b81ee051279bcf8b08da030c25e85089e6b0f3c1c74f338dee3e42798c3b70df22102316c3b70c59227e0ad889f09fd3cbe8f781191ae13cb610082578186095a794c4bf1ebd3c9e37c914c9e4b0eb46a24f1b879e474a154c609029e139c15491ee9e270ee40b54f07874e3c1a6a9c2ad07a6354a788c2a3067e1f044c54f07855a0d441774f058d761db24c0c361130132161e98c8482b303e40ac4f03895205ea77ec5ed263d235646a90f29ce3182c2b14e6fa1ee423410f8f389cdb0f349384e69842e3d4a733c60f0ba139961ae8db3874e35126c9c29d1bb5324e15683af1a4506361d482971c05062e0c5818d10e131d60778d1298e722ac49e84fc98cf18341874bf18d221d4c9af48d5a21a14cc81d46a18c76190c384461b913a02840b545cf806e25aa268c8d50a4508ae32d822a82ff21147c885ed02fd0f662f68dd0869f1ff439d90b880a7014c25192fc842b139c8e3925283ab46f430c419b831236ca0b4d22f00c5031e02584ab018d01462a7804e808b136426b87590ea21d5405b834f008a39c443a8f4d00a23c0c0b480b71eb23cf479382190cb6066c7a383d9006e100c200866d0bd23d6c41f8835059231cc9288c66833700dc0cd81d91e65066e79e86870b9e) (ReplayFast.packedGroup 6 0x18340d982dd0326063c3e58151076a17bc19791b10462004c314816114a226ec30681b30c8e19040c881930c9a06540c781f303ee0d943a782f3109a1ecc2c792b0802706cc0c88013032600640c7801d09b2135c03e80b503ee1d6c11949b7816626da058c1b30326063c99880b0937f0e4c55849b3813228242e6432d810227d20d9c1b305260cb44f789bf136621740d98291154526fe43089b38366278414881b307aa0cb40098193003200744db80b312aa1f2c4e241b3936606cc19689c513de217c4f349bb87a646a24dbca2315462aac42b8aa683670a640d9432f815e1bec19749b387c60fcc2e4923d0c96191c14e8728872f17a453341b3865a27bc4db89bb10620e8c1cb89c510c2216c4f089eb259626cc4ea89c1029e030c0d98f8a872f26ec4db820104f20f7c1f183f30b9226cc429871104ae2752197c193031e0ed411c432d872e27ac19683df138a0ef41bd8279069a219443389e713c20a6419785ed07a626dc42289b302f627041ca875f02d6045c1ed8efd01de243c2b58d6c935f13ac2c78564872f0cb41ef8a1303050cb619683e5138a0e5c46fca9313cd0cb61cb89e7065a0f8c54989c4865b4c4c009801f032a063c1968dd314f50cb64df832d23524c4c009801f11be04146d548dfa62603dc4d7432d872e279c19689c505220a5c4dd89b3136e36244ea432d86724c4c0c88013032a063c1eb8dc114f6237c1d982ed0f5e02ec4f5832d068627021cbd31304f20a4c14e8299138a0e5c6df833904f20a4c14e9313053227141cb8dbf0026007c0ca818f1b8229ec1d98dd385da1ebc0834dc1938a0d1c4df4dbf938a26ec1e083db1216461c4ea8f8b136536ee0d38d3c864b1dac366876c806b07ec01a81f4863f0c9418f838e8fa31f4415a83309b2f1ae46cb4db98bc611b42dd4db7851e469a6dac3b923a9299e2cd8a669b5b100c2028545891a120c28385d0825300440068128818f093c06392d50a891b6636c87a12579369e7f8812f1d91368e2b692b886ef0f1c1bb4d8984fa3592110c27d0441237e1d988de948b17a45224d77812236b2464c58f1191345e1d48d169aa70f54983497d8796483243ac3551aa50c5e3308316901b0e144be4089891602223bbc6ef10191136226887484a30f14128437586de0dd20b3c15102cd06c61b481b08a8f054c2a3438b832a1dda157c38b055d244e1c98912857b0d1415e4221874608820d5c65f035535ce1e58db498070f1c6014d4b8c1e2fbc4284d438c1e32061d683cf15ed2bee15a877e95ef4ba491e4af3840638f2546c3b715192ae61ea838e93eb00b46db9264872f0e541cb89f491bf06540c788de9207240c0584ab1878638a439042b38f020aca549c86910ca278450989ea951b1be48d84a87853a061253dc195031e4e32528c64b0026006400f864d003a01f42ca859b09ea037251ec7510ebe09c2509cef9016527760ca818f075e0baa4ecc3610165014e251805293a3206c40982f092bb139c44f48fd8c06493a3dac27b07b50dde0908d4285bb02c40bd88fd0f6a0d844f580b1138a294405889c511fa1ed41a989c1077e0d844f5895d05ba0b8c4db83950672004c00e87af0bf627640b58585016a0ddc1ed890b230e270400c801f030626cc09181170e4240ec4ee8595065e284a3dac0b112ba23f4320864d13a228f43da836507a64c4a53bc5f71bcd29ce13d8448948b182c2c7862892bb29144f5895d13a1294642d89ee92bb257442d849f13dd293608b8a498b0a496a522c8fd06c202cc05889c5030a278424f886113dd28f6059818286ef2afc1bb4a2394462bec4328af69447216c42f8af29427191c3208191002600640c7807d0d8607da4fec3b124912746058817a92bb02c44e248fda2a237cc009801921a11c1e1ed886711f9161e2fd8f1286ef27144db828113cd02c61e780b08173141c24b40b18026064c00c8195003a02c41d69313071e002c00486db246e02e2058c0b1032600640ca83e10e0d02c6058858712ba292452883a706ee2934059885d14890dde52883a70c8219343f5930d0f6a0dda4aecdf3074e2944320864d0d7a1ed4526931106ef0e9c51e83ab10b229141bb930b06963fd22c3c58701611c1e1c781511bca00222c3c3ab074e1c1c0c88195031e37944fe80b31be61af43608a2313a2204440e8e2114e627bc1d583a70c96191c3208013003e193436f8a7712ba284c55c810501ee0cf42c38ff094e72a4c36f8a8c944720d44f749fd8c8219340c787b513a2288c539821913fa3c7a539c6db031e27f46bb4a23831e087c10d908b13fb20d44008afa93a3274410f821b2131274679582191e8102c60c9819501620e3a383c00b235227441d583a70c8219341f0870714461ed2383c9af144627bc6f989bf0e0e29cc4f047078c9619040098019031e0ddc03e86bf01ee1c1c4fe4a7390b227aa511c9ef1be61af405989e110ba279a4fecff320360b247ec49d187c24542058c013003200740a880b10011240e0c98195075246c48d2838e8fbb0d8c53d407b8752004c0c9818f003a0a6c03d91b088971c148d843778026007c0bc8104858f055c0bd40b383260654059837707ca0f8c1ef82c7071d0dde05983630322004c00c818f1ae637ca11fc4d9120502ce11f85970c1602cc3208019003e193490983770f76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf041e18a1c94e70d341e08a72862b198418a4af795ee27ca6f2c71f251537662b589b51bab36ac4ef4dd3807a49226e0cae91b5628e26dfcdab146935b649589389a87216c55e4ab390b627c2492c5ef02a2182c24f8f910cce1b9444a928b0e3e0bcc0d99259011211dc71a85868e2f26d46a1885f0e2e219457e860d1ad62a541e18d6c8e2f1f2c7c886db093e1e0443283b91a8617bc4da83c30e5611e416183ed07d6183469d8ab324d236fc2ee847d124a24f427d856b0e2d36fe52e8a51159d2ace1dc8d3b15aa29445314a5794ae29445594dab8c0e27ac91c91ee9b3b4abc00784029adb2b5c1f483eb0c12294453283d526b2474c3888ae9095a475c3904a51818629426a5c87f1ebe4d626a1c2c3098e12fc5594d3b87aa1eca648c11b1225320655f8a3498e70f5c1634c5b8bda18a25f7c787113d2bde5178ab187da2aae2f080f918e634ea553c661128a14da161c2c313692a362f383ed01f231cc2114a6b928624e250fc17913e524c605989c68587287c16183e907d63bf425c84d513a6275c3048931137a0f548bd87b30e220ee41db84ad136226e4867892c94cf0ee43d94a5187d20fac30491d902e9287e53584d909aa12e44f88a5115822b24304885f143e2a62528ca6b09b2135425c89f114a218244eb4a5194a2299a535c9f1058629ac54685e9263d2a36418814f07da0fac53d8a8d15b2283c2ef8423114e24143048ad0951b20c40a783ed07d6181c08c8a8d141a179c5498905154e2b7c45383c725962aaa546c607029e0fb41f58571242a2a3253dc5ef263d29ae161860b0c5217bc2e985bf148a14944f88a6b156218245058acf15aa29ec07c8585068a045c97a4ab19062053c1f683eb120a16ec45388bd249e26a4555c9ff08462a12535c60b13e220c416183ed1e36474c3ea83bd0aca044455386091536282c5678d3b01f222ac49e885f0a0629ac5694aa7829e0fb41f585bb117a05ca551c60723de15ec45b91b913d52a4e0a783ed07d6181c2bd8901151b25144f54a7b95a226a45414a6b8f024b0a533c831029e0fb41f585e3120a248423e86dd154a287e0bc8a1e94a3217c4f44a238bd629aa50fca1f0bce178c5034a1f9062053c1f683eb120e21fc4eb83e907d64b942564a1387da0fa40908537129a22f439049ef8f820f1c09082e08587166c2ca85a10ad60fb4161826713de181c4f5894d117a47bc5098a1f0166288c50085e101f213f2511c60713d6253445e83b90f660ef416f4a1f942616842ca859b0586099c4f7856b0c0e27ac4a688bd23de02cc54e4a138b4216542cd82c304ce27bc2b5860713d6253445e91ef1426287c5708a9d0bce05e45064a1f829e0fb41f592150bc22ab40bc8a189427181c4f5894d117a053c330837305bd27be2b583ed15b22b9c4f78ae90f06177c27d49ef93de17742f08ac5141e0ee40bc8a9f157e219457242c38b3616542b588b5128a0b0c2d689eb15b2177c2f08a1315d10b0e2cd85950b420b0c304860715a10b0e4a288b50ad6053c4f58ad915ce0b0c57489ef128222c40598a9f1a76284e9278a0f151228261dc89f587a61eca4f7c56b07da13ec27e878101f2127c50742c387da0fac4188783058625424f5c3ed07d2046429b49318c12030c1f483eb097212bc49888bd1f1514161d392928a0314042d7850493cf0ecc3d18bf293c30c1c01449dd973a2f9442d8be293b3120c95b920a915f0a640d18c648d6311c46488e0c8cc30fac1f68900862f17b4410881b10860dec2934287867a0d04660423b903e19843458773063a0c5c11d87b906ca17cc4ab4039807237e40834085851602120d5c6b1034622bc0d58287040e1e5c03d49d58eb626824e4c5ed0e66211441f837b076619b488185268e67123c8604251873220c41e1834104a21cca4dbc3cf075a17dc4db49c58a5e14ac82349c1a08e414c295904a8f230b343c849bb8ee21fc4850479198b6067a36cc6550f21004e00986d8936f004c57b4985802632024abc0131a85240e0098d4a91bf004c90f48c180264b2244ac01317dd2226009924290df004c96647b380264822139c01304e51e5600991d08dd3004c44a46c58026410a34dc0131391193e0098f968c9b004c3ca464b8026383a155c0130555191e00988888c83004c6ce4569802621ba298c0131cb5071600981c488a7004c374444b80261a6a1f9c0130d890f760098452865f004c99742f380264b8216ec01326a106ce00992c4832b004c4604193802615a20c8c01325d9063e00992468167004c4ab40b1802648d203dc0130c9d0086009802080ab01549a3401fa4d6210a00ec133027e40d200cc133027a3a52009c2f3030606cc16e8193031e004c54683b704620cbc0bc8a1e802706cc16e801f002605e403d4013938a00640598013003d00660d982dd003e063c0c988af0df600741ae81911476006200ec19303660b748cf801d0a62277200fc1b305ba06440c780b107ba007c0ca81f2803f06cc16e80b1003e0f760d9864b0c820ed4057844a803f06cc00f81958f9627141ee8902816306cc16e81930162467c4db401f803e06cc32386410322063c0fa845f0d85007e0d982dd0c9619040c9801f032a063c05989d90c5622bc4ee919f0f522614382432f91be2712179c1b305ba0ea48d886db00160fca00cc9c50027) (ReplayFast.packedGroup 6 0x3044f983ed0bf6127c4ab8781139a2a7451291810baa13ec52a8939230e3e2c54d4a339f22127c372818f0e3e3962514c37f13bd27ee4fd8ae7020e216457149fb887a27ec30188310bb2053c33088b510b226a49278a9093f710f44f1c859146d03064f9837f020e27ec4f18a1f01822b8c78d8aa08183277c2ec883107da0fa41f5860f1e362174552918125022a6c52a8711144a1804061814f018212da50fcae91e362ab24f1c9e315d2287450f8af8943b183c0838af107d20fac8c0928115ae299450e87111472180406184b723ae05d250fc10710d22bc24f1c10710c2278a50ac4bd12c928465698a0b87d20fac503c601095927ee1dc8a07020e282c5088ae3158a2afc4fd4a119f220ee46d285fb143605443078847113a04b42c384f12415282e1dc8da5140e041c5148a33141617544f48ae3143e2a82505c3b91b4a28a424f8781020e0fb427d89391256282c9408f1b14221c44550860113fd282e24f878107da0ee46d28a2909f6099c4b0810715c628545054a33940e28cc5728f33158928ce1dc8da51e36211c55f8aa494532b0c56c8a9d143f183c4db4a15898a277c508cf1b1535282e8ff8a30940f0ee42fd84791f22127c6d2861a93f721a457249f78e3e4a024f9c37f020e28445078a0b13f62804430886910ce286450a8a170c1e46048e989f706f627cc55f8a07140b12f431849fb820e2844505860106fe283c1f683e907d6183c91e89fb1e360f3c3888a1710a2216443187e30fbe286450a82f3075a26dc4e98841140e28343c084bd09f635b425649ff87d20fac26284ac93f7041c50885d30bb2261450c49e9820e27a456d85dd158d27a62ea85d7158527364e6886910ce2bd24b2c3e907d6259425649b9957e2bd21bfc37f023226d21bfc43d06fe26e44da430b820e060a0d8c1b10615274e2f9898493730fa41f685ff0a6e253445e814f1b5605cc1b989fb0bae17644dc8a0d1402281c50c91cb1cae28544318a169373276c4dc8aad15320ee46d28abf139b2aa44318aa4938f131454d49b98756274c4f88abf1cae27a443189ec93631c8c6fe4847877217ec42385870082028420386691b69254654b8abb155e472c55e4949806e3012226c107146612f4516437f86fe26d221ec10713c50dfe08383ed07d6053c303811913d625348dc88bd02e60dcc4a885d513c50b0e1f683eb138d041e1bf844d144a041c1bf844d153e181c1618a970af227ac4a4894d123e22f416f924f079229fc52a92cb25322aa4552843d153511360bc92e30f7e02cc08382c3089a28c45148a1f147215e40a685e710620c543028a2c862b0fb41f48314889b02cc4f88107089a277a498c28d1e79113697187bf0c0e20c40a783ed07d20fac08c853f128a24042f389b0820f11344dc85e5020e163c2b5837f07da276c07c84fd128222c4211893113e126e622681070b1e15ac1f689d313b6178407c84fd128222c4211927b13e20a0c4dc49c78bba11fc94884fc889b26c40bc844c8c6b475c256463187922942083c107089b0dfc4e34107820e26a450282c3089a273425d89d6889b27a494c89b513860f1c6f94107820e28ac0bc8a0705862abc22680b31e3626a45668acb15022a3442b83c715862b242f48a59158111362c58f1b1595041e161860b061e17ac31481070c62123c22646319576162c78d8af4889b12a44ff41078c1617ac314830f089a041a2a9c47300f511362758aa30906123c22685d1008e391439d89e8889b3c6c32c41078c1617ac31482c30c6a18c41f48107089a4b8c2a98ed30922123c06d80371e96450485684050cda198c0ce9143227e47b43fe89e18e76357a226caa313c2113491e49e19ab2000a083c60b0bd618a40bc82c313c22a8c5369229020d29b6161860b02f217ac5538aa325e215944be806b239a29b2553c10914d92a8e1f48e2b0005041e2b285630d2e108400b800d020e29b65368db100052786278860b0bd618a40bc82c30c6a18c41f48491091e036c9478a6d1e1e3f548078ff9043e4bc42aa85531fbe3f244f0901294db26c407c89da88eb344c2f38474940b0dfc49889ff93e23c6c42b89ec93f70fb41f48aa68e2f37640b9402b80561b0a1bfcd4b10ca0b0c38b837f155e17ac6a58abb13f615ac4ff858f156e2a8c51449ff87da2ad46a186f7246e20fc7c883b30f02281444f8a6c93f70b0c1bf8df115750dfe4fd8d4b0e2e0fb451589ff10b628e46338abf14ee15ac1bf83b907663f4c3c08c1313e6288438f818f113e28ba4ffc9fb1a96219451a49fb9a96383c4fd8c731416216c56b8f910dee219456949fb9c1e352c3048c730b1627ec43289e893f7375426b8a4513b62acc55f83b9076627ec07d88cd135227fa559cab31a9510f61f4869f098610f24d7c60b135d383e38b89d294b3183494c8a590c5212e45284de79b562b645588de69bb348e429b4d4b9a9637642cb89ec9bb337646a5cd4b1be31c5c16189cd13a626d4187860b1be2277a6a5c9e913da4b2c4e189b5077e0b0c4e689d709860fa41f58df30c12493c45c860d1a9526f620e841f0c76003420147178e2e27a43069181058626f26fcd231218649226f2c41d093a37924dec9cd143a26d44eb89bd0976294252bca57145137ce4eb8a51137937c62bc8daa9bd310041ff800d2149379e6d58a0e943b)) (q (ReplayFast.packedGroup 6 0x8448c089430f7e183c29a8ae881fb0b0c281863d0c760c2c060843d0bb60eb437882b50d8a45343c081b30b7a03f491e8acf0e220db6300896481fb10f418580c10bb60fb41f483eb09f624e449580fd247a29c43888a06858718f431d830b021a19f41d686c506da2b7c1618327036603f453e42c38c7a19f431d830b075a1b14086836d15be140c06086ff0dfa293c565809901f20b0a1b6c67d0616140c060843d0bb60fac431836d0efe374419385bd0db648f423e8711124224ac508477f8c7a19f431d830b075a1b1421e886315ba06cc07e8a788cfb10f433e885910c62be233ec10d087a2bf442e8af48a07140c4eb466195ae043421e885915a9140e21e84c5097a0db4281863510b227c231ac10d13d915f6086843d159a216456545038c7a18ec18580c107da0eb48e582b50d8a1e040d98ac3113e29ba1b6c30b021a10f457a8ac910b22be41d685f70dfa211215ac6f1064d05762f9818f107d04463d48f06821b15f40ae810d1e36474c28183bd07aa18d452a8a51153504364ef857d02ba10f442e830b021a27c472b89da821b0c2c21e810d0992131456b8e5715822b3c2fb80fd143629c2086c30b06da030421e85db07da0fa40ea86190f7e257c93b8e4b1256250c38885c50b7a27fc29b866115ae044454182b5229a37441ac810d066518de784847c8c6b271c21e41d5818210f42ed83ed07d2075429a436d86da10f2281cf1b144905762be843d02ba0db62ff8603144a3c6c518415d86da05742be86350c6e0dcc418857d0a4a3c6c50f80130a062a7231bc7eb0afa05741b68635106221b44d3897f087a19844ef8637144a28e472b84fd13d228bc07e8a208c6f10f431b8a130e42041c30b88b90c6221fc33e8a0a8cc310f454d8ad1145a2b5c5098e57145118d6060843d0bb605341f683eb0b7622f431a8f1b23a6289454d83d513f518d6060814d087a176c1f583ed0b7622f44ef872113690db60ae857d018210f42ed814d07da0fa41f58aa51e362b942ff86350f7e046c4a3853f15f2251472b88a912022b741b68d38820f10f42ff83ed07d2041a31ac43d0afa2a9478d8ae50bfe05741f483eb24ee28d43888a130e422b4c30b863482bb15f4060843d0bb605341f683eb0efe20c441983a5138635ac4d487bd0bfa1c4448285bb0cc2229c45e892d128a057404887d10f2e2a9451a8ad31f16282c25e8a6109722b2468b92ab14811e5e6b585fd0b8a1f5c3de89a907a61c7c38d87968fa310f41ac8a9f144a15d44f54797818210f42ed83eb07da20c40a68905114e19844a2825b13ce19b403d87970fa22b640ad8a748fa30fb41f487d1022214dc35e856b1059279e41386b315f601ea12dc64d104e1acc12d807a8eff10f43bf8a7f152a2a3c78d8e5709fa2a245428a690ada03f23bfc3e907d61f5c6b587bd257e17f4388877f13ce2be456b821114ca12de7c580c3096d279e3eb92bf135210f406083ed13ce28145728aa514f2374472b878115ba15b444f4a058fae35ac2e282b5257e1ef438f871b05e6373403d42b5856a49d23bfca25147228d48a687531cb915f621e886910c22812281d1d307aa0dec3ea80c1087a176c27e8abf0efe03f40ad856b0c2e15f44558a57127a1aec72685028eff10f45388a2114a629bc25e8a5089fb286c14483b30f4616fc2de86f10dca4b4c0e283830efe213438f82f281fb10f4060815b01fa22ac49e84fc940b285c5028a19087a287457485751b81287621e801315ca15d46df4a19887a03040ab89db1bce2bda502c43d23a60dec1ea8a191b4a2b745178a5d157e2b3c5028ac29433287457c47d98fb21f3c03d4a17887a03042c08ab088eb03040a683ed07d611d2276c5f3108620fc1be86fd0dd615a446f84ed0c8d285628189411162056a507c85327660dec05885d10d9e211219fc2a3067e363a506c71b0b81251e06085e7106205341f683e907d6251a281c0c107da03f42814a01812203bc2c340c1818210f225bd1d7096d2736103820501b9041e0908721247214fa060c107018215ac2c085890aea283450b8a0f09d63c6c2cf8a01139a218450c49cd8be61e8450d8898820f030450a89cd020e2962514cad10ada2b3a4dcc89512064b741ea86930e51041e0838a5f13e628a40c1437f877226e4186837f0b0d297e2fd8957061502ae05280ab00412966570857f0ada296457e49cd942a03044e6926914bd24d649a847e94bf15d452ccae9143e28744348af8939b030450a89cc948f2ba42b98afc939b16242ba8afd139a2b9a514c5810aea3c6c56c4a1581822164083818313da15d478d89de93f73e2c52a49f393e62b9c2bf8ad893e715cc2b68ade93b7277c2b689da93d328c42b68a2e89fb0fb42ea84fc937301049d08c051b69220e1e583ab1b251c1e641814486ff22746da40c193e60dfc08380c113f626e45788ae3020e17ec4ab8aa115de1c1c4328aec8e0f041c2fd89571542183c1dc83ed157e2c14519918113d2291c24f89a915b6297c1ca8781151609ec27d83431282220c38349b986fe27cc06089fb1452296457e85fb0772255c3078aa914da2b7c2ea8a370c0621a457a89b915963e4437286f1112a213456a8711142929b64e689f294b328a41bf89f3018227ec52c89f1139b17d44ab8a33139929661bf80c113f627c4514860f10ce) (q (ReplayFast.packedGroup 6 0x88e0c08bdd00264904059871117be2f147328b750f0a2cb42f382011f16095c45a88a9133a46f471d418183022e6c1118251096e0fa2128c01304fa088c15a8181053e140c5ef8b5f168e08045cd827925962e24596825101862f12281cf91065e1d4c1f5c7d32515088e5968013056a2d7c1118b4703022e6c25b8bdf178a20c49658b8907d62dd419d82a307260efc0a78f8b230e242c1ed8117098322d445b887111ea391a25bc2b516be004c13e85ef0c5a0a0c5968bdb17722f1418ac60906290ad613e81811736004c30682b507aa299c5ef422383022e6c00992cb17120fac5ba833b05460e4c13e83bf04f60f6c48688d711d6088c5ef88311c7e053c59642238726127c7c887810db60b44500822287d709f40c08b9b00264b2c3068bab17be0ad442f8b5f17b60fac13d8b4714761af41b08715115e23ec94543eb80264b2c5c4818117362cb408b812706820d8481a43e997be217c14c8bda858b0edc3d942bf87d20f6a159c6bd115e20b213ec17b0303004c0c0827d16be0a4400992410c1a492c13e8b5f0c8e02cc5ef83cf25962e2479f8b7505460cf46cf8bcf06c616746cb427d831a2d1c10082b317b609f400992410e222cb412b8bc48567004c9658b89078a02cc5ef85e7057d06060bc8b1280272f641628bdf07d62c4c0c084b71736219c4348bdd17b6004c27e8a051e622f3c5ba82b3171112de1628bdf03020a0c5dc8bd907d646dc58983cf096e2f744318bdb1e4e3cc45e285bd0be6180425e885110a62f3c348871b0afe06cc7a88b74896f06340c043158e26030c7c591d7261106061f58b4703022f641f591b716260b145ef831517ba218c5ed91cb17722f142e68683097a180445486db12c2453430c85f321450c561628bdf075a0c546ef8b5e862b12dc5ed8315165912de1628bdf089b0eb470143eb858a2f7c5ec849f1f220ee42fd8b2d0cce180c1f58b47160a0a0c3768bdb177221a443185d709922e6c5ee83cf1b4a21bc0e2884f179e2f14393858111662d7a1f5c2c517be3e4424f8667165a2f641f58b9b0786219c434839517ba2f6c5d58a050dca2dd45c481c5067608445e292f316bd0fae5ec82c517be2cb43018f91093e199c5e2844d17ba218c5ed91cb0dca2ee425b8f8b16be1c8c46f83ea896f12f42eb918712be144c30c444d858a2f7c5e28bd9165a180c7c8849f0cce0ee46d28bab0f263d145e78b7517b636242c080fb16be233432387bd17110b165ec8861173621645ee885d17b63d140be42bf965a0e940a68bc5079e20c411e8f8b0186080406888b510e222a44ce829d1b260d8c68983a716ea0afc1628f9d237a20ea21ece41249d0fb600884f487d30fa448543eba49e2e221f4d1871f162f121b6c20307aa1c8c1478211235635d43bd869908a636da18acd8917890c2e0ad8bce85870a6c6f742b590be46045ed41d5911223042b041078c1e041a086c60f09d617cc41f88450f56041e1bd838112064c6442940fd8cda0ffa060c63503aa0c2c1e7843d10c6041c38882b5075a03f408680c10bb628d4640871f0e3628ac23a8903145a11344f9836c83ab0c2c1e7843d10c6041c38880fd03aa240c38d872515a612dc53041d5887a180c43181070e220ad4185810d0182176c0ea8ae523961c7c38d8ac508ea2b4425e89f312c9075621e80c10bb62a4c21e857306e6046421e860307da0fa438b410781fa0c2c086843d058607541e792771206237c3df831510c628d45728107151d0c5651b8ae7020e2a420eac2b50616043421e80c1239648f42de8f27229a1b6c0ea8acb15aa1a0c52741d5861649dc16182b5075a48f42de80b10d2e1a2c8a686db1e4e1efc2fe80fd079e240c8e580c1087a176c0a683e907d615cc18a81d51c5e12e4404876b07ca385a1f5c43d0182290c562868315a1075621e857303a90b0e15a830b021a10f406082c3247a49dc2de860f0c92453432586db0dd60fac4318acb15aa46ec52743eb887a03045648ad30d06292a161c5c1056b27c421e867d0cc2043442c82b50e221c8c53184b707d50ad621e885910620ad433086010616043406085db029a48f493b860f0f7e27cc18a8ae6856b10f408682b510b227b215ac30b0cfa0b0c38d923d0c1e198439583d7021a10f457e8a47056a12f4260857d07de25421f5c43d021a278a161c0fd06160f3c481843d0cfa1984300810d0182176c0a683ed07d60b0c30b89f1106221642dd8ae7117a0c5451b87bf1f16084453144b7887a18041f483eb096d0b0e07e830b079e240c21e86610c0203042ed814d07da0fac16189650c321c444af9277120a1efc41881d515d10b0e21e86610c0203f4185810d0182176c0a683ed07d20fac1e78903148e20c442c89070b762b9c43f88bd095a28dc388872111be2a4207ec43d01fa16241614475875a1b12161c43d01fa185c31e863b0616043406085db07d60b0c1d686c515be11d419386db0dfe1bf45278637159511d6060843d0bb61e040d98a1514f90b0e21e80fd0c2e184c2b5863d0c760c2c08680c10bb605341f683e907d62bf4330883108ea241c077887f095a1c4491e92770b8a16f430789f30322148a07ec10d018210f42ed814d07da0fac28182c301fa198430082b515fa20c49aa42b5887a198430080c10bb60fb41f48859147218c430c8a6512be) (ReplayFast.packedGroup 6 0x37dc14683a9079a080c91f8e6d0d2a064c16a88e70c7221b20c9ce6d247e0a341d483cd07ce080c4ff81cd115e183c428896502ce064a0ccc00b033247f23efc4fb018621645e6405784921f7c02b84eb0c220a6c307923d145205f437a81a702ce08d2518cb8f10b22e424bfcb6510b22d9a459c78516a113ee5b280c31795015e1248f1b11861f7c307923d14521bd414d861100ae1ad40d3876d046a12e40be89c70302059c45984e50c32257c4b0918704ce1c544bf8859250a13ec5eb497f96ca3e2c5e547159666216459a43df97962f0c5c28b0f067e2dc2113c28307be3e441138714880f00dc20347d19e461f423efc61102fa1844124805707520a5c6de81510752183c1e7885110a61f8c3ef84f112fd28be8d08e57216503b6051816101d911068f88441046525fe0b3897e945b3ffc7fd88051fd928ae1e68203075248bc1c78d1706ba0ea41468dbd079a3c8c13a419386ba0a3410183a90ef63c8c6fd88af046e07340c9927e94531c6c15b47df90a21f7c4294a258d6a01ea16ac3a905aa0f9a15bc3cf120509ce1e59210815b10f46644021840602b41018701037a191c15b8020838f0a3473681c704e5066636d819894431e1c628497fa6be25fa50fc037143e01f24bfc97f0e51287e02e80610e31287695185628ccb07ec33281f29437069c0fb4a19892208d250bce4f00f528564cf846894272174657499f806e47da39ad0891d66050409f8e848e5b1cd4396482b933e3c8c41547358e5e455c39a915e8e5f1cbc39f91589423054c8f14a0b8d9e1c12503d2f926d527961b189e494033fa48758131207508de11b866b046127fe6ff838e8c2f1ad430b45898b1218624fdcca510b2328a4f9c6fb15d527c615180f71c6d0ace1b082b28b3f19342cf41d188da030c0e849ed93da219c43488611a7d27b64f6886310ba34324f6cd0910b2342a4f5c60f230127a63d386b3105d02ee96780ba93cf225496e49e389d6158403592ee8b3f164c3ea88250d76167a4efc68d0acd167e2c984eb0c1e1f542cf92dd23361582495c0db0469199633286c2811f4a1404740a7806e4912047c92b17a9008604780a70041084e1098b1101ee2dca4edc0db180a08e24ebc9d7098a12f45de49d7979213245da49c78c06180459449c396aa3e2c5cb497f840e08da4b2c2031571236e1a68d8c8fbf1f7c4b282b911b622524b2c63b0c7e18f415c925c850f25fc143896519a521ce4398c4e936b052c429497f850e25fa4d9c8611a51269e3018c4092ff0d341a38cba92cb0d2c65c495192a23304686878b19f9254667f8cc30f0632fa4a3cbb7097a2f0a497c5bf234524ae5f5878b16f524365918b33120f216c59a48c38b0216245ea4287868a0a1a38ec3890e39023e0478020916717642ea8bd6915f080c1458230913f2094171882c8fb30fec3ec408fa53a023a054c203051602a243dc0330b0d037600d84f101b90696007810b0b0d02a61da81a48147028c054487980c2409a43bcb1510c62c5a439c78b0f06306a436c86d17d6218c5f4486d90ba21645f3483d9666218c598483b907631644318c569077217442c8c548fa34a741c747978ad208423bfc017001a042a16dc1c50e3e49da071c7bf0879007e2fd83cd02a20eb41018d171c46007c07182da819717ec06546a98036038c35442db82a23e3c71142278bf605441d6914d093e199c3768227107a007c16d87b88ebf0a5c6ed4717a51a07e238ac22d0b0d170639185c1230216f410887d30f9a0c841798dcc8d073e0c0e24321838a488a054c0a90041032e33e83d5077205445d58321093e3e443c9879f0d42191c49787bd01960ae48ef858686430ee424f8dcf05561e4c190467d9f0621bc71883218c8e1f4c9114277864209da330c7cd0c8d192e07d81448c731bfc376807a8c6f1c4c98446359b2e0712190c3210ef635e2318c63f217518b697c929e8c27171430946178532384a0d8c3c30682045c0b788b9116e461c46e88f5121606c21f6c3ed08090306060887a8c27030431c45f3818221ca2e2c0c110f116ee06088768aff0d0446142bf89b20afa1fcc29106ae36f41be83f88afb18241f445738b42353a161c3a9058514d62ef878b1c7512de14d8d448893136478243e9878e045c1a1c0f924750c2e2f584d5057f168498f428f851e2bca15ac3c51c1909f61ae91c684a3239c95842238ebe3e420c0c5fb1e4d004e009818117ba0ad45ed929916be088c13c830b1736216c1e082bf17be2d1c1ca825104fa2c4a128c30b17360afc5a3839503022f7442d8bdf00260ad45ed929916be0f0411182790c1a09441bd83b31fa621445ba8bf10e3e1c6c1a4815d07b637d45e7430b80260ad45ed929916be088c13c924105361c445e28b471e5a2cb215ac18117ba004c42b886517be02cc5cd42238026088c5a382bf173605e415a8b12857f06045ee801310b621945ef894b17b50ad61118b4700260f3c05983a917be0f9c2f38b2d178a3e2c45a88a908e20d745ba422383022f740098223162605e45cd885b07820e5413d8bdf04fb0ee459689f517120d0c15f422383022f7400983a104462e6c42d8865078209ec5ef8bdb04a20ecc7e98b750e3e1c6c1a4844907b62ee448686f7115205741854251802606045ee885b17be17b44328bdb157e21145dc86db1365)))) (q (q (ReplayFast.packedGroup 6 0x257c8c38171017a0f3c7c8849f0cce0ee425e875f04ed12f60a88965071648fa13bc4fb02e1071e05e83cf1f22127c33383b902a22e345b180cb038e1c2436886cd26ca09dc93b44b78162337c12484b7097a217459a44bd966212de2eb80ad096e132442e80130aea046485e83c9097a0eac6ef8b66897b21744318bea896f184497e80ad002604642ba83ab0bae42f41e4886d1bbe2d8a23ac3ad1ad62fcc3de85bd0f3e1e3c8a6436d81ee36ba15ecb7d10b22dea064c3a9096d02c6308818319be0eac1b68b05141a17ec24f80c90e46084414a80b10d3209c47c391050142161a064ccdf0bf628345828611015a004c2ba80d108ea0af427e858913fe049c590871f023649dc8378f790d2e1a6482b90330956032215ec47519be0b6c05680130bae021c59085750bfe2ccc58f8b1d25fe0a8c1e28619127e0af223accdf05b62c1405680130bae046423a92550b12295425e894717960ddc5c2447582320b6c2eb808714aa12f45b8820d97963c445c240879f221bc45068b05075605441e788df0e3e151c23a82f304e60834007808686db337c1d58151015a004c2ba85ff079e294452991810e4608441b685bd0f7e26646c983ab1b220ce414a85d70d3618644af896311e222940a280ef02d635fc94f927d04e22444525499999be0eac6c8815106da02b400983cf1b260a5410887230aea17fc2eb80ad0d3618644af918702e202f44cc827111c619240ed923294a7337c1d58a531c061c52529ca5119be0eac0568013079e364c5294a558aea17fc30c90bd12be0f248c3918294a715d42eb869b217a0f244bf4a5199be0eac0568013079e364c93e811b0232292a34dc4bd14a1168e34d816a834b237c38f85470d8a0bcc9089025034a083227ec4fd250d0c0e08d8119183d096e3eb87bd06060d5438d871f04b6168c8f44a47875649f2144c7a305120d5437886e507e6359a515c11b0f8238324e9c78b1c85269e3d48da0934709fc5f4497d86a6338a3cbca0d0f2e1bc4422496782961ca434a897c92af046c83042b582360ad2317c3510c5d06060c0817c86db0db44b247ad823604645904589893e1eb47c88151074e362c79e86d10b121d4c46f42db9f2217ec6e8866705b60cba325c11b0c9522465b5834b174121063c38e4284a31a4412841ad81f6259a0acc7531f2102b644880ad02b247840d646018c02269a0d6c60f230221040d647a78f4e33ca448cf1b112202b45de8863177d249e6228863188d2416334810c8abf157c2a78824912327ac0ac47dd8f021f72325c33d0c951856272890485f313bc93a40ad82b21844056860f07aa47844f58ce510a220ec39287270c9e05f2056c05702b2184430783d523c227ac67288510e4a1c9c05688910c9e0be2056c15913d6184430783d510a21efc8f089a90c2a02b4473c3a706ba35f2461c61105221f8a434c17d052a35ca3f1d2191bdd1856521817c8ba72bfc04c8b1a8b1317ec7c886a113fd0be62c482f918aa219c616458990d2218c67b8c712376300217cc60313520be44539187249e33444338ce685f326a417c86030bae16244338c0b0b9a323a2c4d16311ce162217cc60305f2218c30a42f98c06257c2e9918718020be45fd461592be461c9278b8c8ba7257c4b091871152493c2e68c68889f045c1e38a2a82b30564227824882b3092478d815912fd13fe1d6927c82b309240ac85b10ba616b42eb85d90c2a183c91e89570e2231240d9cd031a49056612481590c1e0f3c42887e3247a26a478d8bbf1706218c42c8bbd17821c6c0d989d30c9e2dbc5db833f1619113e4ab85fb19bd0566124860f247a1c441e788510fc626a478d8a5312ae274c2fd88c314aa291c43b89d70132113c2e68bd3115a22ac0ac80f9124e24f42da85b30902268c27f4a479e36183c4e988c312ae17ec02b81b307be180425e8a470c322584454919694ab26a402b8b4d16762d145808863067e2d2c0d98b3894a72944523871494a32f3442c8bca949f2c6442c8b16943b045c1a28d7093471b6c50e48ff91fe34ac4318d2891ff217442c8d26844b0e8c37188310b9a026445388ad134623fc46c8224815b180c5278a5110c602b46744a51999610f46754a4f8c06217442c8ce7087a331a525cc2910b230aa523c6031e6d290e2fd8956943b1e0419346d78dae11da4f8ca1d0ac127b61a58f3a8ebb1d7458146d78dae0e3a4d9c8691365007e00f858683570d840d5472f906236e22e0c7450e5d0b961ce89f085b30b9416c40cb8b82032a16dc64305b51c761d7871c8a0b0f2c28249d58cbe2752448c9ed112128ee02b80129473111c47040858406021251bc66d258d28d619d925e92cf15d4926464f8772193a420c86710d2349a0d9ca0d076627fc0d985bf10821bc4179889512cd167e2cf9280945703dc91d49ff876606cc42148e791ce33bc25e8cf491cf13142648cec8b3f27dc38d859e840b0814103847690f7219c4348cb482b3175c0ac43cd879a328a3d3c85d19dd056604c8158879b218c65042d587661eb442041cd81f232fa0d6ccef10c633c206cc24701b100fe68287a700f500ee0d6803f0076161a018c03110f5021e08580870b0d064e0fa90c703f5015e02b89eb0492015c0c98df7050621b20c9c05713d626a412480570326184451f8a2a8327092402b8611147e) (q (ReplayFast.packedGroup 6 0x137a1e0c3c1213a086c48a43c1a18a39a4885437987823052191c2a306f21c8218fd06922aa14b489e42e186ee2dfa0b6c16d094e14da16dc50702590b666bf8586814b0aec052861111ce060a129c42d227d09062df85ca844f4184299913483674b5c0dc40ad8f2e05da052c249044e0294308831e814b092411383cd015a218416d83cf1e7e1494093824103660d7c1d38611147e05f405287a902060bc40f1882701a20b62052c18d079e3cfc08083c905be22e446e811904f20d7c2ba83a70bfe034416c92770e220b8425c84cb0b1246cc052902508ba110c4aa806f035e094c12a820101862d0a170c3c9217a16c468185d885b304042fc83c905be22dc8dc88f5114a04644ad85750bfe1efc3e982e10a7a13942d78409217a12e426586c10b4a0b6405281610646071423985d1109217dc63181cb13a211a22fbc5f71ef240cc127906e8bef204c4e88a5b03c201ba16cc5f902d603bc0a180710f2a11a423989590da20e3c16c82a11a0e07e22d2cb9110ba2e322c4d2771c9623ac5204505a1ae3a7216dc241166a2174598422784920b6c2d2808724aa3cf42828cdf044e162216dc24905b61696430886c85b702b4292812704920b6c30892550b4a021c05681190aea0f340688f79018618644318bca85b70b6c430883a85b717dc16d80b18162249a2fbd1cb10790c7e1d3825b063d14161e783a70bee170c8a68505118249da499c479016102b6056801292031bcc3b640ad84922184056860f136e3c6c43648f38d7a20ba430c3a710c121ee4bd89f08d67030c5e6403f9a0a1f544fb92810e3600fc03d86b3104921d67c588b5115246f4796461981862f222ecc5d90baa34b22e4cd891785160659e8d89172d131659884c516510c7e43a8d6b190a09642e4831e879b0f345a8437389ce04642c085d50c06053c2628619217a257c4b08373230e250c48088f302e1021e8e58086879b09241e68f4d10f621745b1487b84822d9a433c13f027248ea12dc9a904b50f361e68867010e472c4bf486796c6218c5b2486186ba35221e6c86110f60f32430c2db184a27ec433886085731df415c403583ea00d462f48ff86ba0bba0d4c1a922e114164b386d50a0923ce2538da290c3218465b47a38f52040c4c042418f46127c66f416f829e045c260816f048a090447948eb9f3246b2466c3c324e10b2e39182ca82ef0f240bb4899a6be18ec8d646318c6213d22a9d20f07f6154a427cedf1dba10bc76847f58082100a3e2c51f131a1eea386c66724421c323dbc0e1251d006684280191f8204dc74246838d2201ea2e1c5c30b921a0c9d9412982521eda3d5c00d02091806860860082bb1bdc5068abf02ba0dec38f884f0d161d8a208d2b506f629040c88850831f2834208818e89fb03dc0a284fd06d90e861d091328f3313ac733472789d6226227ec4fd11411bf60908c7f0e41190e927843d119a22d43f886428dd71fd484d46c5822e0d14524464391d60b92276c64309da1bac37e87990c8e237a321c7c509da05743d5872711bd0c8639287270d89082e1ea8dcf06420aac1be86430c8e082c03d46438f2648aa190c6430e4e0c82460c6eb0dfa15a2444c90b0b6e429a341c88910a100ee1dc85fb20fa00ea25ec46d1109063e506815d031e1bc447f82f284ef09dc7c542d5941a12f495f87e505a919f62b3892f1182211231bc0c30c6d16f61ea867d0b7a4d6442887250d0524961d2878b02b622046b04911876e043437686c491ff15a449948fd89ce15bc5f748858c0a46322a1c85310a2147c348814b0fd2150c98c47b387661eca42cc40b206d1ed625483d90f260bcc35686e50de23be41b1829d1b524a3434c92bb0c4e2792112c20104491e9e1bc8f8a8a4717a4291453187a604ac42985310fc21f9438d8a250ed91e5e45e872e8f2315a4095411f8db6047a3c7d0c1244a1db21f5c71f07d51d7e51989248d3728a47e646138bca1b8404c85cd01be3ca2300d3a7047112de0a883b512c911c63ea928a83670b6c05881b30c2612dc2ba875f11fe1a6c47e918712be180c4eb8a2f0c3106ce05882db0ebe337c47f869b075602b43de86010e22004c4eb8575023206cc6ef847083670f2485e85b10bb206ca34dcc4510ba31220d2cf910de22c142fd8a0d077205441e984bd0f2e069216dc08704910606359807a810f337c05880ad0c22004c34d818105b6021c3c79255108d1e3e5938b83177e3c445b740878b12021a34dc0b119be0eac1e78d930d351d7e4d987a68e1304641b6469b977e21645e0461399b6217466e45d7867a0db2238ca1319590db61b6847088fb11f423844fd8b5e221226fc65d0f21132608d8119184112f650689ff082318ec208425986a21f5c6f787bd04b21b544b344b7815a004a043c5fb07721e5c04342d58fc215a417982d488231c7c46f440f881e1044309447d81ee0d2c6d74475868e0e4c1ed4277a312071e1ca83c10f6902f627282e0816302c466f84b7049202b4009857513ae184426f8f91093e199c05e8b3104ee1c243669277038e11d417a881312ae2c8213bc3cf0ebe071e4318b32817b02b400985750bae17ec4c285fd13ae18644b0892312be250c8c38f91093e199c36d8119217a0f241e38171038e218c05e87090d9a49dc3df85390b7211f205ec0130aea17ec4c285fd0c32) (ReplayFast.packedGroup 6 0x4ec75045f58bea3fcc0978ecc8beb04d40988e908a53405483a813122591416313837986f214140a0813f1d050de674b904b027a3f0a1bac37906e90e0608c811b184d0cf626b876c813b002404e838d0702002c36d8632864335dc6b742d1807607da125c6370da218d4125832305a2180472b86610bf6261452185fd002615c47aa42d18c6e3c44190424b8c6a1b4431b83cf0c0618241688f4504950b46300843d1e221efc13ac2750025092e35986370da218d41258661022e20cc15183c710ae18043018f1b0c12049c168892113360cf4077924f087a22d43df92770bea14a438a86df126e18b22fac6b310ae18044188637029e18d41d585e30d5224dc3168e3f1bbe0af2294c5f5075603bc0b58091106638ec79482cd0d5224dc02192ab20590cf635988570c023c6c00982d1114218dc304824b0cc20cf408b814f028a493c21e85790a5222f42ff872f07de1aa2168c6370c12429a125c33d073e20c415185df01f61e2c16888e911de23c44848c0324a61efc009824b0d66215c78d86008497045c8c3924f049617f46a982bc8e2b1acc19186dd0d511c1e4d480128dff198c334876c8b83170439687390e9645da32cc8190cb11bf630481728687117c93640538c0e04641a1401f803e014a37ac01f12d1073e00f81ce8da3007c5c546b3803e2f82354c01f177519f600f886a8b1b007c2c64661803e2f4231bc01f165d18d600f8b768c5b007c5a44619803e3232308c01f1915180e00f8bc68c03007c5f145ff803e2eb22fcc35b105917563df839a8b93164c2344085851602144d88dfd0ada0ed41d4817a8aeb2c2c2ba8b0c8b27166c9d341c18dea386a042c59307a20ed4101815124220a2c6fe80850c8e4a7c0d38dbb0cbe07022c9c62d010915d625d8b0e8adb080c70891a68aa30d2c27e45138ac622342b244d38c1217e2262c585143912de32f855087170e2c1cd44998bda21ba1cdc3d50a4d0e2e330917a86f30de460c878318390de63c28a208597007c15582cb17c90dd64398c5886e7268c5b3433b803e2772191c01f17c90b2e00f885f17c10af600f8b608557007c5ce4249803e2f445cc80b317ad08465e9820d85022d120e1c303002506b61e18378815b4d9c6cd40a5961e030c581401f803e0922043c14f0159007e0528087003e2c7a043c01f035a021c5bc886316f6395c5b98f1b00260dcc5b841ad810e007c5bc885d16f9021e052808719be0eac1e78d93003e0af20bac5930be220a423987d8824b0cec2ba40b18d662d9a00fc01f0491015e39286410c6a20a200fc01f031a007c66f83ab1bbe007c66f80b110ba3c6c0098057057605d472b849f00761e0409281c3165613140d641c383862d141b98b42838717fc106856d06e63d545c241259f220eac78d83cf1cba0d643de87d70a8e134c72f82e7038607e402e8124841b17245ae4175966a2d3c071cb671b122f32058c01f031a02c400f925100ae2c54058801f1e36004c07182ab1719038e461801e8163015c5a58b6304022cc41e4839b003e3c6c009861101c60b7c45a82670162395c24f8bd30f0242e2058cf1b00262cc41e482df1172237445a814f079e2fa441880b110e22e341ac87bd0fae1f8c388827906e9038e02b8b631662007c78d8013236e3d0c58a40b1829e0c8a00fc24904220b2c14183cf00ae337c24f8f910dfe02c4071828d040612dc00f838b1ae9038e10882cb02ea015c1418a3b0932038c1068be7062a2efa24cc0570c3105d6165817519bd0c865218012859708441d68057107a180c6c388771486004c16584990c322e3c2898f55087a2f543df832124ed1266521801300ae144c24c8be717960dcc499860117a9126602b8863126604641a58bbd09da2f4c2ea884101f61c1a165ca430026015c24c82cb16c912667c8805710c62d8c499834b07922ef480f80ef0932161a30cc8631e222e32300c4ed177d0b2e5f38b4d1b122f2a108c05710d905d614b8d7280af0924043805681c72d4c7888b6480af0924308805710d2038c38a824900ae271c4bf8637079205d445a88a9240a291c52740e380ae092430887e307c6380a02bc2490c0228c438a8057042227ac3df80131cc6186419c81af0595015e12489c70c0225fc51883c50e2a18dc0ba88b501a20f3c02b867d0026183c07188508cfb0f140a782a30a4a3c440908127169a361471f46378fbe25fa02bc3c501a20a8c51d8057053603247888121024e0ce45f584fb1b0a0e7c0b78f728c031844300817c8c330a8c1e386fc8c033d1412445db84ee2d922bac39318a50df635a89008573474c1c182b906f61f54940867d125e1e7c4214331933614d20b6c3a5106204640a684e701f234e491d88a7230e250c442816d02e10aae2ed85750bad070e198833306fa070c15545f98c6e475c0bb418185ba06022fbc00d239d06063b4876d0e3606020e6c1cd0bc303dc07d8bfc89831c84090814f072626fc19d82a30981175e08d85d68bb31c7c3b545b98b7212b22e5cce50e4a240a2e1d0c30c0109661d382588b63182468145af9e661d7a12dd2cb04b516962f08d368b13252c3da45378bbe274a17cc3810b850ae63e782f881d703ac15c41d583aa2112010c269004113061e284c0899712344ec40dd82a60372253c1530d511156507884c881311546d643cd805e))) (q (ReplayFast.packedGroup 6 0x49c19a856b07322e041a083bf164a233416f8f2f04f222dc07786bd1a8e229447a81470a120344038818110360d84428837b249205540d781f683033dd4823904d039e4122055c0ab10be02ac39592cb170206042cb801302360d041eb81271766032c18b8283235e0a7c81a40aba5962e040c085970026046c1a0812701562ecc53380cb062e3ccc06b87d71ee902ae1cc81810b2e004c0558b248303319c15c40aba5962e0408b83410bde05441df860d0a4a233416f812704f222dc45288f5046e2ebc1f58c6709ae1af420e80d10ad606046a38f2f028e1f34077807110a20dec924848b0ba24964279882701560d8403781af835e0c241518b6c846f09e494c838b232602bc10183b5046d121642f8144857321bc072c5ef263e0544965860d1df2127c9348f910f26137424284930ba2161c072877f09ea048c15c486f828a1cb642f8bb28e4b217c61f45c1816605ea27cc0db23f5099623685b0849b13e41e6415388063c2c20040e78e5a17043a38741221d006e94d8319003602d6307806910f603a4091401b81ce0c64034929b06ba4b3c8e6812301d20f5451381530036060c307817b242627f42e884890169039e94d886f0c1e0c641e788d300d20f849ac885104ca1c940738895071e4b3c126486fa5360c641b2860f00d2048c07491e110f521b64b5866d032214742398402906f4b9c41b47cf8f9e052a435c865028918be1d3862e878b0ef41df83c50556052c79f453598ea04420adc15b110214d23e7cd890c051ef61838f74811b02341c742d987723694799877f05b100c60f981f500623d723dbce0705c90e260a2818310c2092e125817c815b02b47c542638712098a129c7b70f7a094c3e78ed290d31cdc83b46ed8232046c61144c98dda132466c48639f1a424a045c26501151a4e35d84d90d261a4450a92c290bb217420145e1904a07b4414401d940200747e081391fc507360e685e117e92176020918a873f2de407b839e80cb07dc0fe831b00c9213e38781090426023c7fa48499092415c88b81351da521264249047026e3b12424c13902823a62422c8db17420d045c7483d876a38ca41dc35319251f7e896911f08f63d1a3ecc127066a0de23ebcd0f1952030c61d47cf8f7a10ac77347bd8f6e094c21a84291da9094e21c843704a51ede4278edd087610c489b47b5a63226e2228c4511a351ebe28c87b68f37271488e45938b2647c2376c4c9022e310a359c6690e0916de2db8c5510be316231ccc2d10ae30ba2dbc86510b6315a284c93b21564a2a0bbc0c30a1205da1c6c38d139916161a5901e89fb29ac62e44f182464b3c06e863d0805081e30683850406081c4da852687cf107424e869325150e7e5bc80fb180d08b608d817f89fa16b41b6414596620514359817f17d220c41168013073e2e7c42d8be725962e342e384c10f7e0e6c5b1439f845a004c08c8607028a1acc0bc92e3162a1efc21e8b8d25962f9c2bd8550845b1acc1168b9f0fae26a45c68117078e08b45cf817f17d2051435985e70d621efc97142af89d613c4085422d845a26a45c6422d828a0d1c1e1817f17d20e7c41882a310b62f9c8f08b6302df05bc39c417f855e05ec2c28be70d660ee41f380130c16165c62d84b9093e1e7c0bf8b9f028a4b2c69d8b8d045a2d8a2c2c3b9028a0abc5cf834707860e4c359863917a603ec2c28d3b13ea1f3c5b18b8d1ae21ce415185b702dd18e61dc83e700261acc2c782af173e051469d89f5120a043477e8b63171a12e4116c739045a37aa1f3c2af173e0514359871523de2f4c45b8da511ea2f9c8c789f517190abe05986b2845b1acc30682830dda2ef444a81d1179105163de82af17ce2de435983e7162a17bc0bc83b1173e0d343e7885b17d234ec7c887af0f3627d45b18bd3171a16141bb87b5002622dc8c388a5121605140a381c701de01c45a5816b045a08bc31c92611cb11f3e3598117171a27d43ec43e78f7a1acc30682af17ce2de43e78b8d068a31cc5cf80b3247a4b8c1f38be90ee62d8c1d28647149a1ec45e947cf8f9e2de23ecc85b17d11ef65bc87d90f7a2e7a3ecc6b316f21c0c5f482af10b62f9a381c5ed25b10abe5bc86b325962e3415786b30f7a2e7c1a0859723c21f545b183610f2e20a436087a9175e2f4c2c18bc901a2030c7d142af8d661ef40bd921307621f3c5c682af11161ea42ce931f11261c0a157c6b31df22fa45e980130c0e053c3de8b9f23de22d4273921508d60f0c0eb87bf0ae20e641a088cd1e5e03bc306839b055e378c1b08d228faf05e458a47cf8d664b2c1e98be70f662fa43de885b173d1ef64738b6307cf2cc4359860d247a1c441e783a706ba0f9c13c829716963cb45e447b5a49e18245e444b7891e12da3cbc36110591da687b843122151d7e42f88651a411d2e860892a85f7490417d92e28e2b15c438a4739822e04944448a348e2b0d1c07d8f2e8c6b03ac1c7414b85220af4148814b01662d9a0a5c14b052e0a4459b414b8c6a215c14b829d052205e438a85e90dbe20cc92083cf0a4e183444c814b008e4c6427580130c1a2d6c58e8b0316ca18241b1859d1ad62d4c17a83c70242413c836813f24751c56148863510ae05e43068b5d16b62c745818b650c1235ac1f48b528c6b0a4414e8b628c67418c88f8131200917d62fa8fcb209e) (q (ReplayFast.packedGroup 6 0x524303817303ae052c0a288b50cc2235c08187a905e2065c0d182210c59060678d818282e30494191808b0c020cec0b7c85710c205120a4c18302fa022c1d88d910c06049c37a86370da2022c15e80d101863dd41a08861055504960be86d101162eac300812524aa290c31b866106ee004a092c08b02fa2eac300838910ca0aaa045c08b0305044615183c3068e0e4c0b7408b811605141258a4702f9022e0888601049605f41d581510e56049442b83230bf637447c885110cce4ad446f85690f721ca413983570115049630181250d5212fc0be824b0c6e26a4009811903ba052c6b941258c060444300824b0c6e215c191828309da18b46c482bc8223044414b87e304950446088824b02fa0eac3168def028a1f3c31b411182fa220c12540ab8762168a024c0ab0bfe02cc02440d581ee1612024c149024a2c2c0248d9b176501265b685ff01662c9402481251616052406a8423175103560a485ff024a2c2c68a8d3901f249ec1b5836718fa03545c092e30f7e075c68e8f1b176213143048d1081ab24c46558f3d04f20a6c68f8d4d1a2101260b881111e7a0d4415683a7029204945858d13050a14d40778bb11e0e18bc6b4879d0092068c06a4049824a2c2c0a48285012217fc30692e324820f7432387e503c6245c2a9862700923e4a088c1251616052408880ef1a2605c692a8bb2822317fc059924102222ec40b8918b0f6228a41078bb282e34b8c1d393030f3a0ac447f41118bd21ea41af81110b3a355c41782f103d21f620a4c5ff016606045d881491766215c10588a7230e2ecc11b8171174d08de4d48b81249e18245d3417183022ec42ff81712532083e42b814482e3229c8c38f8b194e01240b8420b8416305a0c0c5ff114e461c0c0820f1649082e4308c3a83033c6c0094149914e461c2ff81810292082c009820f8e42083a105c1490bfe22ac49e820b187e060461c8537186e167445388f125c6490496587bf17020ad4608836300ad083e9658b80841702cc2ff4149830217fc45588a517620524059820a829306040a481251616179c42b8d19069615ec3848c3a841704945858d1d0af627b408c8c3e8303049458588ab11da26a45c08f1b17620b942ff87810f0a0f645d94149830226a400981810bfe083c0928b0b01ee082c0c0839d115621f447688a50bfe1e141a5857b05a60524971819700e21efc407869d053a0d5c0fe420fa5962ec2105c18109fe229c8c385ff187e4a646888f8b195506065c085ff114e23c497187bf18062c920a3c7010c8d02ae0558b92824b17fc0558179172502ae0a3872b274621945d892cb1702082c77c8b6d0302051c05591af024a243c45293a30ad616742cb8ba90c96004a105c72d028d060607285c0828f051c5d8834d01562d5c592818104162db41c98739119a1c1c5c0420ba746051c6398b0b028a2c945d8820b176649542d781a51752004c1bb8b808417051c11b418181562d5c9d18145028e2ec413d8b3f1296216c5d941478f9605140188bb32746051c0c041b78c1a14c2055c0ab27464a640db820f2326082c1e183950512004c15c8b810afe1c8215cd3a3259608da144c0ab23c208de42d8bb081570a2411b83d527461f2c53380ab0ebd0a269d1929907aa0f5c68f8a6702f508de9d19299028a08dc1ea81b727462e945d98a671616184c5d34237a7464a64242420b87aa4e8c94c81b7187630d4432885f176230fc1058a671866184c58541b7a746183494c83d510a21efc0db828918f6219442f8bb118fa3be48f092cb18c208dc63c4289a7464a6424293a307aa0b145d942378b8e2e020dbd3a3181a30ec1628724835f16fc99c41858ba62c9a018c72b140a0e242f68031030a3f4c42141858e5628141c48031030a205494541858e5628141c4894b1df206140db8f91093e0cbc111875b0c4e06bc41641b7889a05ea0d7c6991b510616018872b140a0e2495d858902f61cac50285030711010e5cc895d16d500ee77f8efb0a5a3c02018c72b00860e2401886ad0eae0cbc0d74031808606dc395804307121d4c72e86f9046e0a240c285fb077200ec16c832f181e1a5401842378e56010c1c482370de21b941f985f8846f010c0dbcf91046e2a1c3b6404386121d4c37882b91296010c4fc8793036e162477c82d102f5010e02183b9075a05ea021c04306121bdc4a58ef91c9216240bd82d9270e4922021c3090dee010c4fc87a10f261a4c179430989523e440bd42b98d5a1d3c1978f028087010c3a7881d12d9010e4fc859d0b4208dc77c879f0f26208415c85ed0ea6252c02192eb12d60ffc01e849b0da61c5a15cc2370f261e7c410894b1df20c943b6928d006908de3a88f910e5608dc7818388846f1d447c887591cba05ea0d7ce5d0309069e7c8832712da06120c0cc6707d6183496585ef065e4c7c05a8181176502d68c087d5250200fc0d787550e361d6405a92cf104a0374931812303ee01ac8f581a7142d06061cc85ef263e0fac306918125962e041a0801303021d4494587cd08a62cfc5929195119906be3ea92810ace15943aa871b0eb24bc447c84ef104a01ec33781f6830317bc98f84b918ce18348c092cb17020d041df8013174a0e6459288cd05be181c13c88b90d7a21fc3b2871116ae46443658ba6828f189c419886f0c1a46042cb80132596) (ReplayFast.packedGroup 6 0xde48468dd708a2120c246807f025e3f3c31391c488a3072475193af096d0726258908b0392076483f41c983920ca481041c989da072422d909325d6087484c909508a216ac950862109ae13ca228d2eb2132072422885251bae163c27d909b0a92151426d44fb88b6424c263c67b060e1fbc3b884c689db1144292845b212619ec258908b0fd6206c410909b21321dc419484ec898f1f244c88ddd00a9114601b8451098d13ce41f834e88a3116c8498451211a4bac84c867b039212c484584f3211e233c4a984fb2136206c4c744fb8fde4c92279c037039212c48458dd705ee0c1c84d881b11c616a43068408839312c4845845b212600141a8908d25d607640e4909920fe426c3f7877108a2116c849867b0a4a153c276d02109a30154183937c89630ca4810833908b612c402f81f4898f498c81044b580a24082258c131270e3f3a22dc45b1d46119c04584bb05ca00dc2c7932b017d116e04584b50962423422d83548987003420244bb8c4e022a258c9ab20423f5c25844b7825e3f3a25ac627000912c6751812f0d923f3a249c08b10ca05144a5836b90b62f0212bc8cd06d6095a245d0630e8241d2240cef122b60d548a44471938211c488b8533225511c6296879a88d305e4045444d8f06325a0b6cb5d16062c745ad8b670bbe181c0b6443f82f22c0221dcbbf169a1b8c5f54439905e20b4217876a847f08fc2d0857308921b34217927887470e941d18b00872b0e5446644378ea64aaa21ac60d011510ce04c86e3090106460c88522885f1dcc34141918d220642021c08b085e004c219842f002615bc21684f707720ecc0218b088867139c2b789f516fe27bc591442f811626a45bf82c7161216bc533814516460f5408b8b55085e2e54218c4d3172d10be0458a6707aa2d5459185af028a0a0c2c0442d8f021e1c3c18b6b05a62e8a128c25110a510ae01b84010bd21342214d111221a0d9c87e403f8c1600fc38c4427884e1a9220bc4270b19105621384168827109c20a440d884e104a205c4270d55012621f804880eb01d402443f3898601221f3c4bb00910f662c5804880e701cc02443c5886e01221d6c57900910eae2bb804886f310cc024436d886201221b3c42f00910d56216804886a310ac02443438852012219dc40d00910cd621d8048865f10e40244327886a0122191c69f009108960a6822480430a2c0104171855a05c20dbc299036d0c268668862860319ec41b41778c1205da043c609010d0bfe3aa84b685f3430c3a542e780320f9a0e0c29903810b96331834285a71c0c04542d1870e0be20c0c7b30115039677c808a80430f5401040b58cc61fd200bc0170f5500fe30589af23161a5c210800d10d900663ea8f1b0c1e00fc0c0859708e247848e98385070e0b4c2f780b518ce0c2c168851f131a012407287bb105220942f0868905ce07c439487db263205146f182e519620bfc36f87690ff615543bf801885ff217c59e42e581a20b94179c0b116690b967cf858317ad02d616991d306f602d41728da5108d02d60c0860f0b2e0b4c2f78629259627dc15f80b485cb06048f084710b2e00fc3ea82e500921b0441282d10f890b960c0860f0b2e0b4c2f78629084e137216cc14516d6217c5be42d39e3605ea168c18123a60e1c8f084710c1e1f542cf85e9119213ac4c687b4859f12d42da84b0807f00fc04542cba1d243bc39e90ec807f1f542cb803f113e1b042cb8361274220a20f1c1e305963e0417e8fa885970bfc3de41e386023e6a01fd1d306f60e0c2cb803f23c211c478d87d503c60d843cb82eb05ce06ac0f48de30e69078e1b0879703c60baa162c58300910b0607b83c7022e0b042d6864285830d2c3db836d0fe21ac20bac663088a1a3490b91e7270a182c006840502ea21b44d742bd91aa14b42959044857340dc46a852f21f904a636b85d082470384360812306c605e46ca89a70239048e2d08129024605bc26a80a082470384914806b105a0d640914129905e0d641af8179021204a42f4872681cf1d9c0738144856b0ec40bd42638aaa156c096425384c6094c1bc42ab91220d1c1a68b7a85472efc1a68b948537211c24f8f910772187428d82c101124922144c4fb166509d67b281331ee909ce95a842084c70de46d38133026e3a1a12dc4c70091096612c87490e8e43a212cd11f0e9a43b212acc2d02323402129c131027204d4746424b96f20d2c1a38d08846f47c406d8233890617c2110c2210e9221a2110d0410e6240f210cc66924dd082e42c80488413102c02441ff87a209bc1388209274a098a0eec57b13d9065e167823282fb394416e41739cde05cc79082191e9d05ce10b821b216105c61aa91fa82df11a41298048824b1bfc202408b824a022c0b781710c020aac0b982d510d505ce0b7833b02e3022c0be812502de2eac12d82ca82df05f431b808b024a0d441d881511b1607fc0b783231e4a0b543018279029635340a2416f82e218040b7808a82e305f40458125076205446c5825b04b1052629e85b30a75049609286d102921efc0b8860106761f041e7827482e3060c36881490f7e18dc1e3808b079e0d7c78d92771c963cfc37a81270e2217f413c814b02e6180c48b88b9018623747ba82ff04a9052609283230da2022c0be8171078a0604009811b03060f3c1af86371e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x103a288c75d013209945a14503961a2c0c1328b0e89ff2ed40618b5882ef045c0bb44fba4720522279c209227d04a6344898d0d8502360468128857b1b740a242b9857a0ae2278c4830082486c64c44ed8bd64dba271c59d105d136e178871d0c55134610f8b40860b0dec18244b7906a2faa222c83519f2111469844b584d235f2258c68509a112be2f4808a89571d0c0a244a3a52e127224ac145092a2faa250cba116ca09fc0a2449590ca2e8a246d28b0736263222fcd2f10b633d2213cd3510b633ea1b7c7f52436005631d8427002a10820eec4eb0c16217431d8427002a10842b185610fce473207bce8f06a23a2206ac1190c0e15ec06a80f7069607742a8836f11461fb471c4395869a0e52208c4111dd1116e306928b10a6204c8f2441186aa45020aecc2502ba2afc53b86f7141a104219bc49d2156013c19b4451a156127442a444b889611441b383791dd1114676b83352281112e777916706da451a222c8651a65023604685d08867449476783552239109e31e83fb08ed094612888508833302407b8417998a03e45fb4415841212ba206c209075a05221f7c14f0f4d0c863749259104d0c7e119876c81bf17942e680df08650c263b98e1485ef120c90d42e387820db40b9426986f64db2131ca3d089507fe1ab81bb03fd08ee0938f7484671364045422789d60e320f9c51d216d03a60748c9a83930c7c113852f0a5641520dacee506863b6a079c0db193217dc0f9404b8f221c6c9414029841205ca00dc029242e00a400d868d084200fe0068c98803700a49c2804b007e0f640da80f3112626bc11a81c90036184440f8a030c3204dc66b401b8036087c09b903e839304dc78a40f387b200a401f804b1032156444992ad0cb208d418780f3064218420dad3851aa203342ac80f384664ab2066c9af0115012e02580cc81a7291404540cda42e00a2025c08b148a182c7b19224807f00a436d800b007e485c0458a45035e182c09690c0807f485c346865f0eb600643614029803e00a41b6803f0eb61ccc24780cd13aa3b0c295804b09c503361b6801f0e66206476180658a560136045804b9192004a01fc02906da007c4498e6b07b2006c75e8235007e206440f8ec3009a3b0201fc36d112639ac10f866322fe3afc33f803f1342323c3618ec30d1e14ac756819d00b222fc0699267083206d201fd17f1d7e184433184d70806321c007800d0956033473c4029803e0f6400d81871c0a3ad433188931e72012c40c868b13aa26848bf81db046a43dc0b990f9033a435432d86110d8e22fc340802909ae17cc17b9225016a100c3b787e90bd2003430684f1007d012e1ec804b0ff2010409e8fe4809743f44498f39003608d487b81730096207c87d804d8ee220d432d819d118a261c162878c809745fc9458610803f007c75b836d21e1007e1a183c51d69006e00d801f21221bac0e48ea3003e42440a0908b027a3f3c00d804b2126200c206404b83923a8c00f90910282422c09b9021027a3f3c025909905c608ea025c01b003e1ffc848401b83923a8c00d9021003e04dc848401b8096424c0e48ea3003e4244032804b21261114846845703923a8c0268005003e424409e81411f9e422c070801b20fe1a1c134891d04c6223c27b842701e509a60e48ea3009a104c20a84a30a4a018c7c2426383923a8c00f90910282422c131909b063a24644a78de1082d098e00f909103923a8c09e8fcf0cea1e24295802512323c744a7932909ee105a032c36d270a4232025c06504c625e4134804a84c711440e48ea3003e424419a806507de1a746eb86a7081619543299099212a25bc2478263090e125400292fb0a2a0c22228c1c9003e1a7433d907f003607f2134c1c91d46007c848833507de009c01282691f9d012e96f804b20fe0724751801f2122050400d908a888f1354045404b83923a8c00f9091066a012c079406583923a8c00f909100ca028409e8fce80cb0724751801f2122426432a80650282422a032c065211a01ac0e48ea3003e424419a801b20fe012c33d86a712e2034c3e3813d05ee47347e7406583923a8c00f9091066a013433c814121161a9c4b89267082a14940324427804a09a69948f1c8393109c223908d08be424c33c8451000a072448d897904d2109c00f845f1ee110362c89098839307242288005084e103420a84a3094201647c29097240641fa032c065024d072621381c9088e42320e4c4510a4a02fc00f81c92121114622c842680cb007c848852b0a5a019484d4427803e4244470908d06ce424c0f88427003e0eb48484427803e4244470908d06ce424c1a18005006e0b94230908b084e426c2418dd7002617c42ae81392041109e3df852b0026498c2b343198c1617c2134c747081507262968ea7204101fe0d78e7080cb0c74810401f8976116c84980050e8e01fc002845b212601947c2801f0391019603f80650393110c846406584d23c74246907f08a23a8c0e4807f0116166c002845b212619e4026889d212a194c213859912e2019484b4269891a41fc2288ea30392001403f845b21260094221908d0cf2013433880f3212e221c032c26923b6499c0328319082a3e9484d448d88a2116c6cc445188ba01fa0e4c07f08ba116c0fe407f88b6424c0e48ea306f2423425a81c908b6424c751832f000a) (q (ReplayFast.packedGroup 6 0x22c2ce836311e5016614e835f0b4227a411f40498126022c059804900b2030459a8b1f0486063458d40c181261794024805916560064009808b0b3a2c7c2eb87b70fba0eb202cc01900260f1c02480930bca487416f88b5115217340c68b3880930064009808b25c61efc05983d70126014c0248249166a0f1c0eb4049879e022c79f829d028a0d7c1d3801900264b8c3df87eb00922cac21188ad11b206340a583a11635014e1af92410c1a1ea413084e30d8231ba024c3a51062046c15d814d078e181c3908053247622d445c88b701de03d407888a9133a062c48f88f523720a146b080950f020bbc150898b0622219c09d8539029213a402c819b0d0e0304269891d1312104c36c825b0091024e0458b2701aa2dbc0498b9508d22c3430680b3079e4b8c5e08179177e0d7c96580191e7e0bd45c1801309920f1c303805324762edc07787a904c214140f784e282f3022c0498b9501662f042348b0d10ae07fa049c179161a024c0a2819702f22c34049814501aa2dbc07281dc82f32c9c0458179177e4b2c0d88b8282f303545b7808b07622c9c0d88b8313ea0daa06ac179172a0644593808b01aa2c340d88b8307a6299c1b541ff812605120bcc08b02f22c3406ac191164e0b045c1839d01aa1c1a0c8c1ff17820644100c0b3011506465938b9503fe2f041008bbf01164b2c00c8b830026064473185d516b107fe5df8b2701164b2c00c8b830026181c2278b0d03fe05e45ca4201972a0a8c1a380e516dd07fe5938b0d0363022c2f7860d03622f041cc81ff00260d0442d88cd10be2efc13c8145057e4a6402290b504c20be20ffc1b1178200640ff41b18116299c1ea8b590322004c2d78019036106461a0808b23de461c48581c71682252c0a2827f0e722dbc249819081270b1c593808b253205e40598b0d10c2024a0ffc85b177d077642f8bc0836305140cbc865177d04a6015866307aa2684094884c831f022c94c8b55032e2e642ef88411272461c0c74197886a022c1cb808b25322d542bd8b2302323c448408b9716fe22dc104812b23721efc0a4418fa1022c8a0c1c325087104460828b3d169a0444082817b169a041459e808b01b2004c2d7886a820b022c08280b3169d04165a680d90026022c0828b4502f226a458083a316761b1458d410581b2004c5a68b1b01162914022820e81b32d3406c8b3d020a2d14045817901662c042268b4e820b2d3406c8b3d011604140a280b310ae2d3a015c663005504165a680d9167a041459c808b053a3cf4292860d24824a641cb90ab166e2d0c06882090f5a2c6c0938f8881b32d3406c811190b62d3a06cc0d916722d344329255028a2d1416a8b3b06ee2c6a06cc197169e2d3404580d90222060c5048b3a83070efc515411191ee22ec8f78b1a81b32d342bd83491602036459d87c104590416045843f073a035458d40d996022d3442d88fd169e2d140c7886a81932e140618b5281632f0458c8099169d011602292990e560e2402292990e46060c14a81fe808b022c02280d902f202c400c85af019102c6082808b0c4e011406c81790466004c1d68b9716b60f0c8f791871216044480e81c701de2d0c4a5883b056602c2088c341069a2e149658bca820b022c313808b008a03640bc8233172e2d6c5b88347020a004c00c89a917960d945c283d91c3a0442082c34707261834466827b1686252c5e6883110b613045e58d6b1709036611283c301b226947c582df0401036611280450116183426b8233097222e445b887f237203645ac846d0362004c00c85af020906c630483ad023208240a48fbf0959036611280450116034426b8233018603640d88de500260eb410486271f5906c600c85af06d62efa06cc0c3116e23d445c887f044a022c02281790c1a08cc25c826503a2077438887bf00264a0c00c85af108a089c5c8811701b206c2113d187121622dc47a839906e2216c12390d3171d0896304808b008a05e42f7860d09ae08cc25c89c316aa2e5445a88b9079211b4132892310fe1c440ee88532506004c1bd8b7f003216bc5d08ba307b228742f180ef12690116022817a8403004c4d48b5283bb181c061846d0829065e42d8b4c832303945df416d96aa04165b280dd90b62d9a064cb9701632f2c056c85b17990116022808b25c61efc92087110166135c11984b9015a004c1d6816d0792075c05840ad8972022c26b92410e22011405980191352218405640b1976e09945e140ad8a06024c1ef826516ba2d945a8833f16a5025e2f492e32482183427582b70b1e03743cc819108ee077400787b10209011643084b90116135c92087110a0617a43a883cf053a02cc306814f008a02c427f88310bce025c304846d04ca037c5a88b37075203240cc83391b36065c45386150719025e2f385e9079e0a743068b7116b60f241128b43075203240cc83390159011625c808b09ae490438885030bd21d441e7829d0166183402283a90192066419c80930bca025c5b88b5b015b3d0c0cb82270025025e2f2860908da09942598b511c1624b2049cbb516de2d640568bc0808b12e404584d724821c4428185e90e361c7c14e92e30166183402283f7073a14445da8b59139e2f045a08f8b0b620f2410088310bce21d40498097117211ac23783ef001621fc3cc86e9054e0a9416780130ca2) (ReplayFast.packedGroup 6 0x10ae0e282c28847147441f441585860b3c28f44138dfe100a207c9bd02dd063e5d08ba3031e2daa06ec0dd16a9101e8848eb906f243ca1fbceed22d60de48a243efa426051a0cbc19723cd0fae1f380d313790f9e91283ff2542100431d807702dd0f861f3809287bf08b450f43d184c60ed61d68012814710d416f80a287471db40a240a5814a2bfa1d0c3f302890e760498145097e2e5a1cdc25b0733051442f8494872f16dc31c8c30871f2dec5be885b16d50e2e33391c28713035c0a34383a58203044ef408b845a1472029c05301150dc6276808a86d7116c045435f891a022a1acd1bf0115012e025808a869310ac04543198632022a091c12301150a6e14d808a867f148c045433d8f22022a0bac17501150c96511808a836f06dc04541af835e022a0a9c15301150c7e42e808a862f164c04543118a12022a130c26101150b9e173808a840f081c045430f94ce022a185c33d01150bee17d808a85f3316c04542df8716022a16dc5c901150b5624c808a859f0e6c04542cb87d6022a15fc2bf01150b1e185808a85874a2c04542b39bca022a153c9f501150a9669d808a85470c5c04542a19bf2022a14ac9c901150a3e98f808a84ff16bc0454271872e022a137d17b011509b64fe808a84d74a640454265a5c6022a131c8c90115096e77e808a849349240454247861e022a095c12b0115090e254808a847f252c0454195832a022a118d303011508be920808a845b182c04542278b1e022a112c59d011508162cd808a8407165c04541bf8b2a022a0dec5a10115059e26b808a828f18a4045410b8c4a022a076c623011503ae30f808a81d317bc04540e18bda022a06bc5eb011502a630e808a81470f54015408585b6301203fc35106f23b9203cc527011500ce04586c91ba63262010c08b2532022c01981bb076a05444b280eb004249248bd808b0c1a059a010c08b004205441da896507aa183469d8033037a0a2c0dd820314221384051856d244d00860458151076a259430680330376008449b84e1244d00ce042846900fe0d9403c8033044a198c054825303fe049a054c08b010a0ed40a8839b09c2259203fc08b00f200cc145807f126e02a406b8a1b0715035e36086bd09b901fe03f8079015329ec045407f811601fc36084d909aa022c019828b143602a41028469076a17bc0a893430c3e469c2b6870504e21b3c91785d10a1a042a03fc46905160ed4101934304621f0c8d3407981160214234807906ca0a1c102807f0b2a166c00980af8e1e049c04787ad20a101fe042846900f20d941458033076a01fc14781bf0cc901fe101844080f3022c019807910360e6a03cc2250116205c1cd405b811616842ce83b5028e010405789da8067022c019808508d202a4145805b0b421654231859b08ce0d940fa8205010a049c2348013076a080c03c810b07aa284203cc08b06ca0a1c1da9249045e1db403c903505960e0203cc70f011e414489191310e8a0e0202dc28b0152080c03c403385160ed41018033115e016c07440338152080c0198079a65603a2019c1e903ca035c05484690066004c04280e1076a080c0a88079107201fc074c3d504d901fe101826b245e0e3c3e8882b00fd035e101827101ae09ba03fc28708e100ce045808501c217bc305807f00660abc2b188790c5101fe145808b076a49242f7805b126e182c04280e104060544138826d269a0e0c07685d109de022c030807901d2079403f8d3d147a1372074c08b04e201fc26e8c6f0c2e098a070c08b076a049c0748c9b0516182c070922f2492059c1384225851607ea042c085040b022c1da8d3a81ab03540494147811616742d085c2810b054410183d1076a484404281471bf907fe1ea85ca83bb082482b41b18d5e176200fc01f1d720d54879419b9d6e43fc19a801f242e44020cbc00d099d06461198f04831b0cd487a418b85320c7a0bcd0390e8e40f20bbc7ed0fe641e20adc669080d052627385711555035612d81448183198c4d040b3841e025e05980970092022c94c80d101822c84595833f10c22c7a060c08b25320e9443081570426023c38781091ed6030416080c881832da43628b72812f022c02480930bca025c0228a450026049c08c857b08fa022c52285e90126183492083cf25c61c6c1cb88e3260610bc3bd877901820f9c4308b708183370c833808d10020f848244097811617a414e804902ae024c3069241079e4b8c38f871b072e2ca41f3846d01be04441d48199012e238c98186e90ef608141c740b3811601240498b8f0c1a490494c871116ca2f2c23680b3072e0f9c0bb8b32816701245e58bd50afa2cca024c0f5011602cc2ce85e900b2012404985e516420064029931f00262da47a18b5307160fd426e40b380b20514024808b0126030407a8b8716d224940598b908183022c96580e5011601245c38b911642108c453894325c600643df80130f5a181c62e40598116030406a835f00b2467206ac0c1006201240ab821301aa03d45c38b6917220b143c58501128222c46cd40f5a596022a06ac0c1053a00c4024808b0b421aec22486db01aa0d64161870d105d03565c38b6902b62e42060c08b0bd20afc0188049012603043d280d501ea2cd45948b2108da0f9c16180df163503d6045859d053a011435e818281ab022c40a92e28183))) (q (ReplayFast.packedGroup 6 0x3264008800f01b643144498f5322820004292853309ea41b43ba93a522de20a47db81ed0cba0b8c1964067805a013c1e8806680d704ec88d4055808e0152033c36d19320104032c13d1ff900b60278ed70976112c7748067005a1fac40f88191dee0004032877101b632647548041049a3a42016c04f097601ac0b3847900ce112c4498e731dd23b5c96080c10ce61a3c0f681e7000201947578ebd1d5214ac64c8217005a004c007889707064e9473e406b80ce013c25d844b112639cc7748ed723e248947548065103207b475e8235042e0442032c0650001019e76684bb1dd2013c2258047027e3a4402ac0eb00a313c405a404f80ea019c039806b25e2438c023804f00a224ec83a800100aa232c8f68077045a1504113812f092e036c80a8f592196133401286510c76067c21082bb0efd01de027805120ea018c28c812f2029013e97890e301ae011c8b383c522ae120c03f800100ee013c009852f20e901de3428047045a17442aa9075060e01544678953025e26ec80a93a122f101d602389bd045a02040a9800f001a1084957863b07fe147418f407380ce3bbc035c6630d1a01ac03b840280d7035c3318047242e479c116800d080a089c18c8483028d019e023806b00ce3ba41938ee100e63bdc9d08e910116035c241807f000201d411685d10aaa04cc750408b8cda03f4201800f001a26f4957808a80e7019c77483271dc2011c03980010ab201fc34b849d01021084006815280ff035c24184a280e7019c77483271dc2011c3b8807301ae120c9788eaf00ea149411685d10aaa131c75040758026013c2978ea080e7019c7748803008e47c47548de909ee0f3474889bd045a0202033c067044e37a4033822701b63aa432b854f1d4215340008541040608b42928047092e39cc978802d1d5e015446591ed033e0aec2638ef7263a09ca033c06d1d5e12ec0318ee1044a145c77b80671cfa014449d90ab1d42000477a83070fde093c2528ce1066e32ca035c32f00d601cc25d80630a32401c097805120c901ce19785250a9a153c00084bb20ca04bc978900721b61fcc9d084b10ee24582035c33500e601d4197915300d608b402392f121be01fc0408153201e003c006812f255e042c8f9906c81030dbc918407f845a149419a832f22a6011c06b848302ce174494b81450aaa0004191906d096204bc3b8900f274245ba035c06d21be19ec02789bd00ce42ac83684911f6e45b47a9824f01020312031c41f083a18ec261403f8d3a00fc7f28ff71f8a3f6c0f081eb064e3f447f68ff925d6195c5168fff05e20c0416483f316e100fe33c836706a2400c7e38fdd1fce4bac0f581e120123fbc00288050caa42bc18088cb23da4d840168f0d11ca1cec803402f81ee3a2a00dc0a909760984101929519310056031801b002a00dc035914500fa4cac1a8805d00be3eec8aa856720e6438410e8001007e07ac0f2842921921cfc97b8245119626548f68f57045612440178a0702c2404a01fc015225604c480993a1104e00fc8ba406b80c600dc00d92eb097601ac9378c050ca2000403f913d229e1cf4053911d100a498c03e905f00be0c0486c40a7806e3014000913d0e7a07ac092814480ff018c01b806b180a49bc25d801b25d60d448b286790002194401b932b1f66498c03e87fd0e76029c834805f224a0c0486e406b8976018c01b801b0a3201ac995807f06a219e47d980a7224a04c49319068814f4bac8b287fd0caa07ac0ec910721ba1d2463b407f80c600dc995801b0976146403592eb227a453c7d887470caa1ff4194905f026244740f581d921fa436433d8c7680d740041a8900a80c7006c00a83f70976013603f8edb065e44f201fc7fd0002004c0d38835041234ca00dc01522d6452c00d8ef306aa12ec8ae401b8036395400a916b006e029c0548084803700548b58001003600dc975917d065241ec03e805f21ca069c41a803f03d644bc199882705fa2004675403fa2ba00043a083a28037005425d916a802b15ac1d6801b002a018c01f8edb06ce3bca01fc36d066a452a00ac01b07b20eb400a8071066a04f409b803f002641ec80c810b00824e8420d883f0abe45f425b8000802b006c1ec83b5045a28e401f8ef31ac6005411b848f09223aac97880011cea196c0ce8eb123da19ec4f04015845a15ac6b18de9095e13ac4f185d1002a367201fc03f22ba0cd4772403f864e0f14779401b807e006c0a0403f809a01ac01f80cd242d00fe01f804d8336479c00dc56b03ce031c0f6801b009a0f6416283ad03663b6c6b183431dca059c24788930906000400982351cea0c6410d821119120d8c63641b3875a0db409e80132002098c4c9419ba3ce05060cd836d028244720cdc0c7033603ac2b5804d075a358c767813f09063a4c00985f11325066e21981410369065e06b828e818f15ac1d68fd700c74e7402e8567002501360cb8063075a0134912406380c611847764063a28a066c1aa912b22aa133c9128893016a00441318c6f1eae404c8b9812f20e6076c03190e1018e3eea0cdc13b016a404a0c4c6890cbe028c9af411586f20d447454113875a077200fc01f033503160628113022a06ca062c1890b8a16ec468889b0372045c062418d831a101a21cc63b0d724b02217c68925810636217836d031910be75a83671d75) (q (ReplayFast.packedGroup 6 0x6c031802e803712ec002881b104606f41018225002600b40318015007e04bc00d4011800a0a8c0de8203062200f403281bd044a301402091f900e6080c0548011097606f40028823008200bc11280db1042206c132805f217e01e201fc03f00a90046008883d0c624802032c03d044a086202fc39f014a217c0e6403d807a001440d822506be49ba01ec005104606f405b84bb1042080c0008013028a1cec3a08481226e20d41048bcc805b080c07a8126800b06f411280b709760014950922524620192002c20300260014018803d097602dc0de8225005a49bc97580372656498c33486ff052603d402f82090f5a013a02fc6ed009e016c5e6883520ca0d4483a405ba0f20d44833404fa0b641747bb883505e500b6002803d0976013c0168762809f0014018803d037a089406d804f0df610dc0fe404f837a00f411280db009e07e202ac0951d31013e00284bb007a1db41018013016e06f412f869501ea473c03487ad00aa00fe0279059065e4152016c005007a03b405480c5037a080c11280730cd200b432283ed025900b6373832105b9001601e81bd044a036c036800524de4bac6e788270f7e00b417891e501de08949378669037a00dc03884bb040615ac009807d24c6017c4be803f07022e340a188a1230e250c390840d189900fe01f805b0606046408d885f1855016e245873b20c900fe1f987470dda122a016c03d044a00149378669016e06f401b80db028a498c25d807d0efe03340fa8279005a18cc39d803f245a4192016c7470e8214a2002c03d000a00b404d80b7097606f40368225011601040848405180a2634073829f040e016a016c0b7097600f40de822501b6080c01682f101164a544b5402d805a001401e81bd01da02a4062822501b601049d091dd104e174470c836a800b01b4002817b005b12ec01e81bd0406089406d81010762026c0098c0502e2029c0004005816e12ec01e81bd005a089406d806d040603c40209029021230141bf80210002004c002834705b1001607b83a10412001459e821f1e9103de67a8cf90dbe31aa078c0b7097600f40de80658136022a01ec2250d9206f464c803d102e01b40bd80650491033602f8069011503160368c3c816f080c11281bd00c501b60de8203044a018c05b81bd044a036c03680c50976022c9d08469018f042494783a7189501b603680b7902e0992036c1bd016e08949ce805f01b607d2003c061000e01b40c940b7853a0a4405b40c5840606f4980809b84064a540de82251932026a05bc22524de263411740a5882e0aec07d84188093012405240b5845a06fc0a340a78f5a051439d848a8117022c017409b844a036c0fc9295024e0cac4b58826805b00b404d9115065e446204dc37906aa447a045c08b260a04bc09d8355208d026629980959d3e0d4474d408b805e00b498281311d3e0d4474c407f9daa1fac351897323da495c04d802d10423b62017c02f00fe3fec1aa90048103036c3d792a7076205c42d3407f805e04541978ff6809b01348ae8ef306aa452a03bc29d061501ce24390c080d7083c59a4067a3963c9c05b40559d363a7c1a890ab1d31013e1aa837920c500ce21a8250805b3b1c76283511d95009623d84d0803714cc768400fa5a21daa000c01b0066013c00780250002326401e835500823ff49128023048200b429285a7252a208c2fa4033801e013c0128001193201048039139244a00f40118241005a08245e18033161e040407d8b70806703e45e1402d9932010491280d70026080c019821326ba019a011c01b001e013c011913906da454a011c01b009e0f1420840018046003c00d835506da454c11380130412145c8b080250d92401c112813b224204bc8328bcb0fda4c3c00040238036013c0079139078a1044112804f001e009400d9139078a10443648ffd008e02a4011802d21ee04ec0f6911a805b09e401681e700d500b611a81730221008e01e84cf0172326200dc023009e3b5c0078ee1068610440128047005a013c76b800f1dc20d0c208801b00aa145c1138ef7034e004c1048bcb179a200442d87851d9a2e5c1ae8b7080ab008c06b800f0482013c0128ed71dc20d0c20886c91d220154039803326ba084a019c663020e00ca039c04f001e006c0128ed71dc20d0c20886c91d223b34033821308d20aaa033c0db0cc60d6417891c325b613e4032c37b00f10156007801b009e3b5c77083430b4e104200dc04f001e009476b8ee10686104410188170026006c00085331d4100b601e8c990a0e02a424b4023809e003c0128ed71dc20d0c20886c91d2247c426792251d52008c01e8517044e39cc0098ef70676197416683e1012600b42ba888b16e100b60c380f1013202542e288c703410096007804f004a3b5c77083511ddd0096012832f06aa451a012d15706f244e2007c04f001e12ec225400f801e03ac012804f005a12ec007917f112647c402a876101820b0a02ac2e3046a0442012c1670251003e01684bb001e206402380eb00a20094894813b201d009602380eb00a200b4027836d00c9003e016804f00ce03ac02a900f11263d4c0128001001e47c491290c509ee01cc3f5881f22de1dc426f400f82164504023847902ce120c2e8800f04c6280c0098209028a2f3442f8265172d003e0078019002501ce09d9128801f) (ReplayFast.packedGroup 6 0x24c594846d15fe00d425c804900ca0bcc04b80df1bda0442032c16701262bfc2f28b2908da12e411f8243030a047c8cb403582ce08cc8f8803502f602440b3829d008a061411a8751045d0166950804d844e0f7a01ac0d102ce08cc25c8093021612ec0bd804516522bfc23685e500b211fc599892907b222c4780828500ce2cd2019c3eb02dd009e11680128017017c119802700c200cc026803506ca019436d843525061d4c005804b0de206dc095826b045201a2032c03300c2017c119804d006a0d9435f8027086a012c13580d125061d4c095831b0cd607dc05f831d0cce1bc40db801304e2023c088818f00ca01b47d04065a13e085c08c8f18809b484c05a4035804e00d43a982c3086a4a0c019806104e2017c324817b009a1c3c009828704d60192026c49f256a193a01ac6bf0066009c21a8271009a00d40fd86fb02b501361358435046601340df89a9035e21ea026c6bf046606c43b5803300c2009c21a827104d6017c009810f00f2357447d815505b60574026407984d600cc0308027086a09c402f804b0de2199c155806581a20234038403380ca06fc0308027086a09c4135805f002600cc37986fb0dee012c4228111121a01e403fcbcb0bb62e8203cc0dd2102461c48581c705c22e62019c06501da00ca036c28910b60bca019c06d004e08cc14c81b108a61b6c00581a3075e01940df8061086a017c03c8033233e02249a19259217d01e621a8385071a1de403c406d80ca06fc009826b0d7e15ac0308027086a09c402f807f010246648c28087058604ac03c87531aba0ef485f833901de01b2043c02700fe02048c2843504e2017c8cc89ad00ca06fc03087e906a60ab415a82ec81030184013843504e203841d982d30c3605ea03fc31700c901be1a28ccd183e075c6674065846610d40a3921300c32184234843504e2084c21a827108d20424135802700be0994100838b045e1d3c14e83d704661cac04780d1202e3fac7b59009039e0a247ff880712ee40447f081bf021d009e35f8026808309ac068402780fe08cc3b1876d04d60344032802700c206fc009829d04f21c6c21a827100be010406b837102ba0fc40bd844308ba0cf409380af121a02ac03782990396036404081211e2e413c10f9022808301fc119826b01a201940138061037e004c02f80930fbe01043df87f30256027c144823a808308cc3b6809300c206fc009829d086a09c4135805f00822e845918b990086021a020c07f04661db403081bf002615ac13c87630e2210d4138826b00be022c5958b5d04ae0102045c149011604641e18d4081172ccc57f885b1f222cd203fc2330eda01840df8013053a10d4138826b00be2114025812b07e21efc04982ab06b201fc0438b23069a2cca043c4e70232181c62e894d117a47bc5d18b55010e2e5a03fcbd5069a2e62032c2330eda020c119876d053a09ac0c5876304ba009c03081bf002609e438f871b0e2210d4138805f01d23e44068934302ca01943ca863f067a049c02682b1210e0bac0e5807f03c6020606c8b8f121a0e545bf407f85120bcc42d80d901ba24347968b9680e3023c7d34065802610d49a691df0ba2439c27a812b24b21df4177804d850e02ba013c2330eda009c7c88082804f0194119876d053a1d8c135805f05320974812808302ca009c1b283130255009e119876d00ca017c21a82710ec601840df80130532020c0b2829d268609ac812825d03d6077c068872b05760d4c1288127109601c401382890f820324486402780fe009c73b804d1cf501fe7b08f69009b1fcc04f4027825e009c7be8f6f1ef6196c3f9804c80e303440388f6d1f0204bc740407185120bcc42d8b9905c22432034c35307760c4a032c33904661db403081bf002615ac14e82790ec61c6c21a827104d6017c395829903be074c0f580651f220344034807107a60d4c387844300fe09241c8808b0102023614482f310b6063a045c951119a0dd2040cfbd1f5e39fc4c18f9480ff058c253920a80e303a40a88339002610d41b283b104da03bc07f82d700da0ef403c90e7011901b680e890c80d303a40df837108860fc419e8365024e01bc05540658466020c3b6406184661db414e843507dd017e11980050d7610d400c82cb057e098402f8191053a484a02fc42523e901561548bcc809b42a42054041978610d4138403d81ae126a018c48100620de41a88ee280633b64197913a805f08b4289402da54203f486183ff218200040d381c10875006e00282f8802b117c6984011800a065a007c1eb00c2003a002c4bb000a206c11281bd1046004401e80b7009a005406d872b10421fac00d802d06a219dc76c8ea50caa4aa403f8975005e47040208c05000220d433e402d8022005405b84bb000a006c4118225007a3b5425d8005103608940de8823007a01341018013005a026200dc4bb000a08940de8823007a208419784810976001411281bd104600f40188203003600bc020805f180a00fc0008013106a046c02a401b837a12ec0028823025e00b401f4015844a06f400288230976004401e80310406006c0208c050ec6000402f90ab0976001441181bd002a00fa02fc081024d005625d8005104606f440d80150406004c4108533023644ec41a805586b62e4201ec1eb04321db200dc4bb000a208c0de8203044a)))) (q (q (ReplayFast.packedGroup 6 0x3df2057c6c1014f11a405380af01ea02ce00c8126815f02bc00282e504a502be002882f01ea006409393a10b9e094a033c4691cae019a052c291037612d204ac015105d021e00285a6810b049c0a280130f5a025203ecb8f022e2cca03cc05f00f100ce123803280f30054002922501fa20ba034cb2301862d52011c2890186037200ac00500460b9c00a816f00f200140cb92a0802b005402ec0190769005600a817b000a0b9c011805d07ca011401a848f0166112a00ac46901d20b9c011800500ba016c01a8045091e120c0758f9106c2005202ed33500460b9c03481eb06c60d840ec81e504d2087469e817b014a00dc03e805d000a0544074816b01d64e840438825010a0112052c4911c9101a601a82e700460014034805b008a123c22580eb01660f9414f817b06c202bc49b4069806a008c0f281eb06c6137401a8005043a01a424883c11bc602945a540b389560632052d1090e76442a034c48f1431005651b882500320052011c01903da1af41ad836303e2207c40c80050026485c0a2812702f60ae424f87430e6e1d343d683ad0046072417f906e803b224c7008035000a1374247817500d207a401b82e5003a08d4931804d00260eb41e080f516961d0c3d6906c80d300d470080eb00a213742478001000a00d42558734803b03ac0f880d7006e0b94931804d00260eb415c801d1c1201a2018c0bf00de1fac01880d3014a115c03040a590122004405806f017e00c40698227095e45a472287990a42120c80684dd0276116477340898fd602940a24031817e01bc4d4822d1016200440487eb068a0d2c0628265040211a41178089047a02ec4c691c30062051c06b80b2806306fc2a6806124de00c205dc265079e08bc2348201135208b405d80c681672c1c0598b90818f018426e898d01ae470c8b48e530a8502ee0df898d238645a42328eeb026a04ec83880bb20210226044885716f2239c64e4089811232f2062c06f1352236a05fc06f13521fac42289a906720a746d9834506962da2044c8e7193d01be04480bf00de08041a2814510ae2e42037c34d017e1fac14380c503020ef492a87f700dd0316044834d068a335442b8cd0817f02fc06283d3018e0326187817a817f022406283d303020ab421a928302561f943f0880b10021fdc19c834d017e05ec15681510762040c4458d8b035220ec4069024817f1fac1cb8ba310ae109c680825509ce177c3038539017e25145ff82670762494c07789ca818f02243f5834d0696092c42b8cc2818b02240a2808904020d2c06280c710ae2cd2063c2010fd6051442b8ded11ce038c08240c596f2215c5be4089867200d421a80c5053a36cc1a2834b01122da2062c8091002202c3fb87eb018a002c055826b069a0d1406340c5801602ac21a82b3018a009c9cf9148818f333c64a8303183e13ec84040c5886a198c02540bf89fa169205bc0b71ef23e8c0988f66816f09d409f81391ec102d63d68012815f0bdc26540a98906020692c866d0ba214741f64015802a05bc24180d700b61744247800100261de4054913f04120204057882f0cda142c1f640818ba21de405a8423010102d60f9844522d102be40a81a722d220d45e640a9802a05bc24780010e760512042c0d700d1016e042805b06ce0de46ac40859c8a356c1b68e2c80b738ac19a8d54802b005402d84bb015200142d384af0a2e141c009817b02a2127c2e8839702320214334812d14150216000930120c9016e00a80a9000a169c28b801302f603540a8849f07fa02141cb800102324c0483a835120b5005625d80050b4e145c36d81a7072e00541a7803100b60d4400993010232417202dc0050b4e145c25d86db034e00541a78031072e44ec00993010232016a00ac0050b4e145c36d81a7097600548ad8835000a125200ac0050b4e145c36d81a70e820e8400a40ad8ee608c2055c01304120042050c4470141029e06d93a1018d029642b84948143035c05a409f806a49ca04dc005051d026606989a9259e100204ac1790e9a1d24831408f87ea0b7a045c2210116023604687430e9241d2046d03f0e7640f2045c0350d9a1aca043c2af1eb502060d38359061101a624185d105ee444a030c0c1085e0b0a008c08701020a7403480110fd600d4030822f0b4e1bfc5144087810221845b8808104ca1efc01a80d308d201a4009856b00220d2c045808702fe2fb47888bf8811710d414e803501131bfc02540878dda265a040c08702f63ccc04040878102021c008823f04d62c3c5cb8093168629cc5ad4087810208fc008826b04fe2d6c5cb8b291686004c13d8394810300440568b9680d3002c21a8027806a051c12384af07cd004601a8bcb00be00440ab8019004e485c855927302f5009e5e5801102ae1af4002803502de021c04083fb02f60a741b1818280232f2c002803500d203a40a380271796149401a800500be004404086bd081d020601a8005035e017c1a4803708c202840408412802300d40084087806a001402f816f006e04944b5808183d620ba034c06902f501e6257828e80d311a4587406781ca0422022c4dd006b09ac01a804500ce11a45914067808a0f5c594823300ca2ccc4838b29006a08cc11f8223034a09fc84f80130566049c3d6820a80cb001400c82e701ea004c09387ad022500d6022817b02ce) (q (ReplayFast.packedGroup 6 0x12440364033800e0f5c0a2885f05b20dcc6488b9080630b9c1cc402f800e0074141802b80020f5c013c05f0731009621a800b0711008e0038484803b10d40058324802300041eb83988017001c000814510ca001c000800507ae05141cc828302220a0400583d50191000600089a9086a001c0098001003a00440a280f507a62e845cb8325000e10d4191802b075611442794011800e004c000801d01ea2e841e98145172e00440038435040a0c8c015845104120e847168545226d007600384351352004c00e857b08d248f413282010796005c0a283571bda009c0118205004a0e9c15688e7210e151c9474023800e10d40a28017002615ec01382650f7e48f410080d7064600ac011885700620a440a58b351c3e38641e48119017a1742013c435000e0c94191802b0062449a012c06f109d008e21a80070976005c015803104b1007600380171bda04441ab89a9028a2ccc5e58d8916ca02940b483f8801f001c1074001803a00040038435028a080400780a1064a08140098857166a2e441bb8bd6801f001c21a801700c20514191826501ae003c0a38023004a48a46bd855700b6000a012c007028a0c8c00b80610402215c1ec8b351722045c83540238026049c3d683ad20d5003e21a8007002e01840a2832304ca003c009802511c6049c04387ad07fa0a446e584090109003e003856b028a09943df84690402089c42b8031166a2e445eb8b19078e045c0174001886a005c2348b1704022fac5c78b3300fa2f2c0008609064a0fa41028bd48003001c21a801700c211a458b82650f7e08045f585e716660f1c3588b7b247a1c440a28bcb0c121bf41f488b9116e2f5443f91b9001e004c069804d091e0fec00081ff0e8609f4005401d803a2e841638065172d0076003801d00262dfc59183771e222e645b5925501110076050801d000e00645d082270021007600c8ba107b2008c1ea801c804710d40038145064621140159127011206041b2401d800e05145d08323172e2d5406880690e263ee42178fb480232e640218088801f001c1d082090b7214fa005c007028a04445998b651aca2f2a003c00b0046001c01b801100ce1a6a003c435004600e401b801d0156004c0079301000e4cd48c0826510c2009c91e88fb00b21eb481b8f77206241741798289048a22ca007c435004600e400980ab006a46041328027247a01041598059024e1eb4027874f007d001e01b8035001e001a008c0350066034c15980350066034c00980ab004e004409387ad07c24152019c039004611a40198bd71622009c04b40398402008e0bd8023007201c201bc435053a05ec01c803500460be47c881590dca1bc44f38086806710d401984f7244a46d401e86b5006e091c15b8086807b00d423986e7007900de03a817a806701d427b8033254200dc602807702f500ce03a8033013e05ea019c07509ee00cc0398048806700cc27b8079086a021c07680db180a1d4c860800d013a49840be407980ea01260418048806710d401a803280eb13dc0118071886a00d417c827f010d003e0f8800e80db068c26d4067806a0df202fc0050129016600b80ac80af09ac05140538e9e0622028c4af0f31012e320826e809300d43b640478d6a10e2013c435001626a40258027010e00d437f829d007205ea00ec435000a091c00e403b800a20a2016c0051059009600b82fa804710d4011846901d200d41358147000a05b41e4890c804710d401c846901d2054401a8147000a169c02389a904d621140b6802500220344011860900760ec44f9811100fe09dc5cc842d16fe045c26280ef02d600b4244854a805b0c347bf4025886a11a40748035028e001401c85a71352011c0168ba1173210b45bf8117009203f43c790c300b20c5c91290c1205e419c14c8f19007e009403a4049886a03a401a8147000a00e404c85a6805b10d401c80e9006a051c002802d086a11a40748035028e001401c85a71352011c42d8b91022e012407e878f0542489413c83b102ee244c1c74049800a169c01a8098808f11a4486403b8e1e0a1c1b28070807300d4069843501d200d40a382b302a200e4799829a80730044055803907c2001400983ad04d6011c01d8435000a11a40a8818f0172222a023c43504d6034400280ab00262ccc14481191eee049c1fd804a80770d3442d8b3516ce06b480e827701de24dc088403980220014234803504d603447d5806d00d100be07c902a803b10d401a826100f1005e1b180f50166006421a8005002e0c9401d803901a2098401a8e57095e03d41328d97045e0f3c3e681c507ba1b0402986d5105e024c05a801d028a0bcc04686dd07c6011c31a9318803b10d425780b71b06143c98c4017886a005c01c8013075a0074130803509ba12bc07a80050906142c2e887ad1b8d005e01c801d0f52001423484eb009a00bc00b8252803b006421a8039000a20a4417826101ea004c24e83ad003a094c42482090dda371c028401d886a00e4002882f04c207bc00e403b8072001402b822e80730014057882d05ea10d400280a7064a02bc4178039133e094a01cc435000a02bc416882f014e0c9407a84690212360401c82e911ce4a9463281f9052e047406784350246019c002832500be11a400c80132392012401d8092809311a4024403b8e1600ec3d680b1057a) (ReplayFast.packedGroup 5 0x3a4187809b0386049c045400b800e0004049814500062cf43098b0880070f5c0058003002249a40bd4011800e002c00180e500222dcc1a38393028a00640098015041a23345954015800e000c00580110002024c0a285bd17862d7418a8b2a8007001c001801117aa002c1eb925516f62ccc00a83b9054a0a9c5b284a10e722e3a00ac003003e2f2a008c011002a1f2a00fc00b0006003400e83b705490056005800307720a9400e80e500290076003800101260514599831516c90056005849f0f020ee41538001012611b42ee80050032004c09385710c0a1eb46e48dc5042a0aa407d8b1e8023002c0018b291796039400c8b710e2a004a006c0070002024c0a28b170c260442005c007028a217c21a800700062fac0058bd707ae09846b580191722004c1df834118e62c6459a8721230e242c006837307b611d484187a305b1003600384351ad60064093801302360d040008145059e0b7c3df80450d6e262c045836904f22332005c023000600040498beb000a03d400c8b910026049c59a85710236372402a4009886a0edc275822701c22444482864503aa3962001c00710d50006003800107ae002c0018447058e0e6a001c0070002035c004809b00160f5c001800d0731002600083d7187a10d4005848300060fec00682f70a3a004400480070016000400e83d700c2015c00a8de3053e1cd2008c435000e120c0018051002614740058491091e0fec00083d7003a00340a28d1b0012217c0f48057179a2d3c14f8028801b10d406b82d104b6123c24184228007000c00c800b001a0a5412d400d800e000c00c80108007001c00083d700060b944a485cf034e009a001c063086a00041eb800b003a000c06b816f00b6123c2418081034e0026003802a8007485c012802d000e10d406b8663193246d402b83ed001a378c14f80090006007a016c0070829009600380c10d721a2c07a801505be0a7c079401d800e00041eb8283003a00c40038025003a002c06b802f013600641038033006e1ae401682df006a1a2428f807b08e610d406d91b507da4a2411c4037886a035c02f805b015100ce0178025003a00cc2e7805e806710d400c8013003a03d414180010d720b7c01681ef03d206ac18288510f7e00ca01ac777085500b635c86ef00a610aa012c435000e0094016801d0251009621a802d003a009400a82c310a200ec34483870c9a11cc28e402d804a00740178015005900be003800107ae0a0c1cc4025800e0a0c00083d7073200943df8283000203d400c804b0f5200cc0094025800e1efc00e82830002009401780c1008e03d400c8015038a0b7c00986ef0066))) (q (ReplayFast.packedGroup 4 0x140018ba10112001c21a8003000203840218b990016004c00484eb02f6043472f86a108a9002e0058003172e000c5848b23000e000c0218b9924aa2dac0008093028a184c7888b3d032a2dfa005c00300862e6492a8b6b061e2c8c1e98f1116fd0016001801701ea00645bf8013001600445d180051646181c92788b5117a248c5cb80070c0e053c00080930bc6051436e8003062a1cbc7948b5509ce0244010888b1731004621a800b002e000c0008093003616f416a84b9172e2d543e981d1164500160038017000600145aa8019002603d40008093028a2c8c1818430800b001c21a80010126051400b800317461b74584800b0032004c13782df172e001404880110ada0ebc5b58015173209841fa8044802b20c42f2814d097a0cc2008c28b0015001600380190026005c0018b970c0a0004049846d073a0e940a286dd106217940a680051e524e6c49484e509ce22c45cc815f009603bc19f400b802e000c59e800b1612001c0018001012605143098b968017001c00c80f5002e000c00081450386049c005870b0196397c24f829f05862044110400b800e03d400c8001024e000c00b81c30016024c0a28b3d0dc2004c002903f20da0a7c02e8571011e2e62005c007003203d400b80030002051413c8de307aa0b7c5cb86b90016) (q (ReplayFast.packedGroup 2 0x1c001800904020004049814500160c5400788e716cd002e0038003040201aa004c0030012001c00182650f7e11a4000800516662dec00e800d0c1210f41d4828d040e345c0cc8313171d00262348201001e2c645be8b3500120b0400989a9172100262bd800101262c645be8b350bca0d2c3844003800e) (ReplayFast.packedGroup 1 0x380050002000c100814510ae2f32002c00517960006001800500120004473801c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40132 : (runProg 6 (evenMask 217) (s40132,get4 s40132 0) p40132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h64 h72 h76 h79 h80 h84 h98 h103 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s40132 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3065 64),Z7263,(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),Z4147,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5145,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u45 Z2384 45),Z6442,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3337,Z7490,(R u1 Z195 1)⟩,⟨Z1216,Z4479,Z1216,Z1216⟩,⟨Z1948,Z5479,Z1948,Z1948⟩,⟨(R u49 Z2588 49),Z6746,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z502,Z3591,Z7661,Z502⟩,⟨Z1370,(R (R Z4753 u8 8) u72 72),Z1370,Z1370⟩,⟨(R Z2160 u34 34),Z5739,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2779,Z6894,Z2779,Z2779⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z3823,Z7846,(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1487 93),(R (R Z4839 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u12 Z2255 12),Z6094,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2946,Z7066,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3094,Z7308,(R (R u65 Z34 65) u97 97)⟩,⟨Z1117,(R Z4203 u79 79),Z1117,Z1117⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5249 u79 79),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2472,Z6514,Z2472,Z2472⟩⟩,⟨⟨(R Z273 u8 8),Z3432,Z7515,(R Z273 u8 8)⟩,⟨Z1254,Z4535,Z1254,Z1254⟩,⟨Z1983,Z5538,Z1983,Z1983⟩,⟨Z2649,Z6774,Z2649,Z2649⟩⟩,⟨⟨Z531,Z3671,Z7707,Z531⟩,⟨Z1401,(R (R (R Z4772 u8 8) u72 72) u79 79),Z1401,Z1401⟩,⟨(R u98 Z2182 98),Z5786,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2820,Z6950,Z2820,Z2820⟩⟩,⟨⟨Z908,Z3878,Z908,Z908⟩,⟨(R u29 Z1508 29),(R (R Z4856 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2285,Z6162,Z2285,Z2285⟩,⟨Z2984,Z7115,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z3206 u125 125) u128 128),Z7339,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1151,(R Z4338 u103 103),Z1151,Z1151⟩,⟨(R u98 Z1845 98),(R (R Z5277 u79 79) u103 103),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2510 113),Z6618,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z316,Z3489,Z7544,Z316⟩,⟨Z1315,(R Z4591 u103 103),Z1315,Z1315⟩,⟨Z2035,Z5605,Z2035,Z2035⟩,⟨(R u84 Z2674 84),Z6826,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u12 Z585 12),Z3715,Z7777,(R u12 Z585 12)⟩,⟨(R u12 Z1419 12),(R (R Z4804 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2217,Z5907,Z2217,Z2217⟩,⟨(R u64 Z2854 64),Z6979,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4002 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1555 29),(R (R Z4874 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),Z6258,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3009,Z7176,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 Z3280 64),Z7370,(R u65 Z118 65)⟩,⟨Z1184,Z4407,Z1184,Z1184⟩,⟨Z1861,Z5433,Z1861,Z1861⟩,⟨(R u113 Z2550 113),Z6694,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3545,Z7616,(R u65 Z434 65)⟩,⟨Z1348,Z4667,Z1348,Z1348⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5684 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2750,Z6858,Z2750,Z2750⟩⟩,⟨⟨(R u80 Z708 80),Z3759,Z7809,(R u80 Z708 80)⟩,⟨(R u84 Z1454 84),(R (R Z4821 u8 8) u72 72),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2236,Z6018,Z2236,Z2236⟩,⟨Z2885,Z7037,Z2885,Z2885⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4030 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u80 Z1644 80),(R (R Z4894 u8 8) u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2336 45),Z6371,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u127 Z3038 127),Z7224,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3070 64),Z7269,(R u1 Z8 1)⟩,⟨(R u93 Z1082 93),(R Z4158 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,Z5176,Z1765,Z1765⟩,⟨(R u45 Z2397 45),Z6466,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3352,Z7495,(R u65 Z227 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z4491,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u98 Z1957 98),Z5491,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2602 113),Z6755,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3613,Z7667,(R Z508 u76 76)⟩,⟨Z1381,(R (R Z4757 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2165,Z5747,Z2165,Z2165⟩,⟨Z2783,Z6903,Z2783,Z2783⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3849,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u12 Z2261 12),Z6114,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2964,Z7086,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3101 u128 128),Z7313,(R u1 Z38 1)⟩,⟨Z1131,(R Z4215 u79 79),Z1131,Z1131⟩,⟨Z1823,(R Z5255 u79 79),Z1823,Z1823⟩,⟨(R Z2482 u128 128),Z6570,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z290,Z3452,Z7520,Z290⟩,⟨(R u29 Z1266 29),Z4543,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1995,Z5547,Z1995,Z1995⟩,⟨(R Z2653 u20 20),Z6801,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R Z562 u76 76),Z3679,Z7713,(R Z562 u76 76)⟩,⟨Z1405,(R (R (R (R Z4776 u8 8) u72 72) u79 79) u103 103),Z1405,Z1405⟩,⟨Z2192,Z5812,Z2192,Z2192⟩,⟨(R Z2836 u103 103),Z6954,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u84 Z924 84),Z3889,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1528 93),(R (R Z4861 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2293 u76 76),Z6186,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2988,Z7126,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3254 127),Z7345,(R u1 Z90 1)⟩,⟨Z1158,Z4354,Z1158,Z1158⟩,⟨Z1849,(R Z5283 u79 79),Z1849,Z1849⟩,⟨(R u113 Z2515 113),Z6638,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3498,Z7550,(R Z325 u8 8)⟩,⟨Z1322,Z4607,Z1322,Z1322⟩,⟨Z2044,Z5648,Z2044,Z2044⟩,⟨(R u49 Z2687 49),Z6832,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3721,Z7784,(R (R u12 Z591 12) u16 16)⟩,⟨Z1426,(R (R Z4808 u8 8) u72 72),Z1426,Z1426⟩,⟨Z2221,Z5962,Z2221,Z2221⟩,⟨(R u64 Z2858 64),Z7001,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z988,(R (R Z4009 u8 8) u72 72),Z988,Z988⟩,⟨(R u29 Z1567 29),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2321 109),Z6267,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3023,Z7181,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z3284 64),Z7375,(R u65 Z128 65)⟩,⟨Z1193,Z4423,Z1193,Z1193⟩,⟨Z1869,Z5451,Z1869,Z1869⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6718,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3563,Z7635,(R u65 Z447 65)⟩,⟨Z1353,Z4687,Z1353,Z1353⟩,⟨(R u45 Z2095 45),Z5703,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2764,Z6864,Z2764,Z2764⟩⟩,⟨⟨Z715,Z3763,Z7820,Z715⟩,⟨(R u29 Z1469 29),(R (R Z4826 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2240,Z6038,Z2240,Z2240⟩,⟨(R Z2890 u128 128),Z7047,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4035 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4899 u8 8) u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2356 109),Z6386,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3049,Z7231,Z3049,Z3049⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3080,Z7275,(R u65 Z21 65)⟩,⟨Z1096,Z4171,Z1096,Z1096⟩,⟨Z1783,(R Z5225 u79 79),Z1783,Z1783⟩,⟨Z2435,Z6482,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3366,Z7505,Z247⟩,⟨(R u84 Z1232 84),Z4503,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u98 Z1963 98),Z5504,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2612 113),Z6759,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z512,Z3619,Z7676,Z512⟩,⟨Z1386,(R (R Z4761 u8 8) u72 72),Z1386,Z1386⟩,⟨(R u98 Z2173 98),(R Z5766 u103 103),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z2787,Z6911,Z2787,Z2787⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3857,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,(R (R Z4847 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2270,Z6126,Z2270,Z2270⟩,⟨Z2970,Z7090,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u45 (R u29 Z3115 29) 45),Z7323,(R u65 Z62 65)⟩,⟨Z1142,(R Z4231 u79 79),Z1142,Z1142⟩,⟨Z1827,(R Z5266 u79 79),Z1827,Z1827⟩,⟨(R u49 Z2493 49),Z6582,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3458,Z7534,(R Z294 u72 72)⟩,⟨(R u93 Z1287 93),(R Z4558 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2000,(R Z5560 u103 103),Z2000,Z2000⟩,⟨(R u84 Z2663 84),Z6816,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u12 Z568 12),Z3688,Z7724,(R u12 Z568 12)⟩,⟨Z1409,(R (R (R Z4780 u8 8) u72 72) u79 79),Z1409,Z1409⟩,⟨Z2207,(R Z5833 u103 103),Z2207,Z2207⟩,⟨(R u64 Z2845 64),Z6964,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z3979 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1532 93),(R (R Z4865 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2299 45),Z6206,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2992,Z7143,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7350,(R u1 Z100 1)⟩,⟨Z1169,Z4362,Z1169,Z1169⟩,⟨Z1853,(R Z5296 u79 79),Z1853,Z1853⟩,⟨Z2522,Z6658,Z2522,Z2522⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3505,Z7555,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1330,(R Z4627 u103 103),Z1330,Z1330⟩,⟨(R Z2055 u8 8),Z5659,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u113 Z2714 113),Z6848,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3733,Z7797,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1440,(R (R Z4813 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2225,Z5982,Z2225,Z2225⟩,⟨Z2869,Z7016,Z2869,Z2869⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4014 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1590 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6282,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3029,Z7206,Z3029,Z3029⟩⟩⟩,⟨⟨⟨Z141,Z3317,Z7380,Z141⟩,⟨Z1197,(R Z4439 u103 103),Z1197,Z1197⟩,⟨(R u45 Z1886 45),Z5461,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6725,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3572,Z7652,(R u12 Z460 12)⟩,⟨Z1357,Z4703,Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z5722,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2771,Z6871,Z2771,Z2771⟩⟩,⟨⟨(R Z746 u16 16),Z3793,Z7825,(R Z746 u16 16)⟩,⟨(R u29 Z1474 29),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2246 12),Z6058,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u49 Z2895 49),Z7055,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z4043 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u98 Z1750 98),Z5092,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u109 Z2360 109),Z6406,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3055,Z7241,Z3055,Z3055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3087,Z7281,(R u65 Z26 65)⟩,⟨Z1108,Z4183,Z1108,Z1108⟩,⟨Z1791,(R Z5240 u79 79),Z1791,Z1791⟩,⟨(R Z2457 u16 16),Z6502,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z267,Z3382,Z7509,Z267⟩,⟨(R u84 Z1240 84),Z4519,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u98 Z1969 98),(R Z5524 u103 103),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2616 113),Z6770,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z519 12),Z3647,Z7699,(R u12 Z519 12)⟩,⟨Z1394,(R (R Z4766 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u98 Z2177 98),Z5775,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2810,Z6929,Z2810,Z2810⟩⟩,⟨⟨(R Z904 u20 20),Z3868,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1504 29),(R (R Z4852 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2276,Z6146,Z2276,Z2276⟩,⟨Z2978,Z7096,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 Z3171 64),Z7335,(R u65 Z66 65)⟩,⟨Z1146,(R Z4247 u79 79),Z1146,Z1146⟩,⟨Z1837,(R Z5271 u79 79),Z1837,Z1837⟩,⟨(R u49 Z2505 49),Z6602,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z298,Z3464,Z7540,Z298⟩,⟨Z1304,Z4574,Z1304,Z1304⟩,⟨Z2030,Z5587,Z2030,Z2030⟩,⟨(R u84 Z2669 84),Z6822,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u12 Z575 12),Z3707,Z7771,(R u12 Z575 12)⟩,⟨Z1413,(R (R Z4800 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2212,Z5863,Z2212,Z2212⟩,⟨Z2850,Z6973,Z2850,Z2850⟩⟩,⟨⟨Z962,(R (R Z3991 u8 8) u72 72),Z962,Z962⟩,⟨(R u93 Z1536 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2306 45),Z6238,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2996,Z7154,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 Z3276 64),Z7364,(R u1 Z104 1)⟩,⟨Z1173,Z4387,Z1173,Z1173⟩,⟨(R u98 Z1857 98),(R Z5310 u79 79),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u49 Z2527 49),Z6678,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3531,Z7603,(R u1 Z408 1)⟩,⟨Z1341,Z4651,Z1341,Z1341⟩,⟨Z2073,Z5674,Z2073,Z2073⟩,⟨(R Z2731 u125 125),Z6853,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z693 u16 16),Z3739,Z7804,(R Z693 u16 16)⟩,⟨Z1446,(R (R Z4817 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2232,Z6002,Z2232,Z2232⟩,⟨Z2876,Z7022,Z2876,Z2876⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4022 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u64 Z1624 64),(R (R Z4889 u8 8) u72 72),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2332 45),Z6358,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3033,Z7210,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3325,Z7385,(R u84 Z177 84)⟩,⟨Z1201,Z4455,Z1201,Z1201⟩,⟨Z1924,Z5467,Z1924,Z1924⟩,⟨(R u49 Z2578 49),Z6736,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3581,Z7656,(R u12 Z472 12)⟩,⟨Z1362,Z4715,Z1362,Z1362⟩,⟨Z2152,(R Z5730 u103 103),Z2152,Z2152⟩,⟨Z2775,Z6876,Z2775,Z2775⟩⟩,⟨⟨(R u80 Z819 80),Z3799,Z7834,(R u80 Z819 80)⟩,⟨(R u29 Z1483 29),(R (R Z4834 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2251 12),Z6078,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2933 113),Z7061,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z1039 84),Z4138,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u98 Z1754 98),(R Z5130 u103 103),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u109 Z2364 109),Z6426,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3060,Z7258,Z3060,Z3060⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3066,Z7265,(R u1 Z4 1)⟩,⟨(R u93 Z1070 93),Z4150,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5154,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u45 Z2386 45),Z6450,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z218,Z3339,Z7492,Z218⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4483 u103 103),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u98 Z1951 98),(R Z5482 u103 103),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u49 Z2589 49),Z6748,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z504,Z3593,Z7662,Z504⟩,⟨Z1374,(R (R Z4754 u8 8) u72 72),Z1374,Z1374⟩,⟨(R Z2161 u34 34),Z5743,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2780,Z6895,Z2780,Z2780⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z3830,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1489 93),(R (R Z4840 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u12 Z2257 12),Z6106,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2958,Z7082,Z2958,Z2958⟩⟩⟩,⟨⟨⟨Z35,Z3098,Z7309,Z35⟩,⟨Z1119,(R Z4206 u79 79),Z1119,Z1119⟩,⟨(R Z1815 u97 97),(R (R Z5250 u79 79) u103 103),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u80 Z2474 80),Z6518,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z281,Z3433,Z7516,Z281⟩,⟨(R u29 Z1255 29),Z4538,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1984,Z5539,Z1984,Z1984⟩,⟨(R Z2650 u20 20),Z6794,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3672,Z7709,(R (R Z559 u76 76) u79 79)⟩,⟨Z1402,(R (R (R Z4773 u8 8) u72 72) u79 79),Z1402,Z1402⟩,⟨Z2185,(R Z5792 u103 103),Z2185,Z2185⟩,⟨(R u127 Z2822 127),Z6951,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u84 Z920 84),Z3879,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1509 29),(R (R Z4857 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2290 u76 76),Z6170,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2985,Z7121,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z3207 u125 125) u128 128),Z7340,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1153,Z4347,Z1153,Z1153⟩,⟨(R u98 Z1846 98),(R Z5279 u79 79),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2511 113),Z6622,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z320,Z3491,Z7546,Z320⟩,⟨Z1316,Z4595,Z1316,Z1316⟩,⟨Z2036,Z5606,Z2036,Z2036⟩,⟨Z2675,Z6827,Z2675,Z2675⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3716,Z7779,(R (R u12 Z587 12) u16 16)⟩,⟨Z1420,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1420,Z1420⟩,⟨Z2218,Z5935,Z2218,Z2218⟩,⟨(R u64 Z2855 64),Z6980,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4003 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 Z1556 29),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2317 109),Z6262,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3015,Z7177,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3281 64),Z7371,(R u65 Z125 65)⟩,⟨Z1186,Z4411,Z1186,Z1186⟩,⟨Z1862,Z5434,Z1862,Z1862⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6702,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3546,Z7618,(R u65 Z440 65)⟩,⟨Z1349,Z4675,Z1349,Z1349⟩,⟨(R Z2082 u72 72),Z5693,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2754,Z6860,Z2754,Z2754⟩⟩,⟨⟨(R u80 Z709 80),Z3760,Z7810,(R u80 Z709 80)⟩,⟨(R u84 Z1457 84),(R (R Z4822 u8 8) u72 72),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2237,Z6022,Z2237,Z2237⟩,⟨(R Z2887 u128 128),Z7039,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4031 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u80 Z1646 80),(R (R Z4895 u8 8) u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2337 45),Z6374,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u127 Z3042 127),Z7227,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3071 64),Z7270,(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),(R Z4159 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1770,Z5187,Z1770,Z1770⟩,⟨(R u109 Z2409 109),Z6470,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3353,Z7501,(R u65 Z233 65)⟩,⟨(R u84 Z1228 84),Z4495,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1960,Z5500,Z1960,Z1960⟩,⟨(R u113 Z2603 113),Z6756,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3614,Z7668,(R Z509 u76 76)⟩,⟨Z1383,(R (R Z4758 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u98 Z2170 98),Z5748,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2784,Z6905,Z2784,Z2784⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3854,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1494 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u12 Z2262 12),Z6115,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2965,Z7087,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3102,Z7314,(R u1 Z40 1)⟩,⟨Z1133,(R Z4219 u79 79),Z1133,Z1133⟩,⟨Z1824,(R Z5256 u79 79),Z1824,Z1824⟩,⟨(R u49 Z2490 49),Z6574,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z291,Z3454,Z7531,Z291⟩,⟨(R u29 Z1267 29),Z4546,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1996,Z5549,Z1996,Z1996⟩,⟨(R Z2654 u20 20),Z6804,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3680,Z7716,(R (R Z563 u76 76) u79 79)⟩,⟨Z1406,(R (R (R Z4777 u8 8) u72 72) u79 79),Z1406,Z1406⟩,⟨Z2197,Z5814,Z2197,Z2197⟩,⟨Z2840,Z6956,Z2840,Z2840⟩⟩,⟨⟨Z927,Z3892,Z927,Z927⟩,⟨(R u93 Z1529 93),(R (R Z4862 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2294 u76 76),Z6190,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2989,Z7137,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3255 127),Z7346,(R u1 Z91 1)⟩,⟨Z1160,Z4355,Z1160,Z1160⟩,⟨Z1850,(R (R Z5286 u79 79) u103 103),Z1850,Z1850⟩,⟨(R u113 Z2517 113),Z6642,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3500,Z7552,(R (R Z347 u72 72) u79 79)⟩,⟨Z1323,Z4611,Z1323,Z1323⟩,⟨Z2047,Z5650,Z2047,Z2047⟩,⟨Z2705,Z6833,Z2705,Z2705⟩⟩,⟨⟨Z618,Z3722,Z7785,Z618⟩,⟨(R u12 Z1429 12),(R (R Z4809 u8 8) u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2222,Z5966,Z2222,Z2222⟩,⟨Z2859,Z7002,Z2859,Z2859⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4010 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1580 93),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2322 109),Z6270,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3025 u63 63),Z7183,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u64 (R Z3285 u63 63) 64),Z7377,(R u65 Z129 65)⟩,⟨Z1194,Z4430,Z1194,Z1194⟩,⟨Z1871,(R Z5456 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2555 113),Z6719,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3564,Z7636,(R u65 Z452 65)⟩,⟨Z1354,Z4694,Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z5705,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2768,Z6866,Z2768,Z2768⟩⟩,⟨⟨Z722,Z3765,Z7821,Z722⟩,⟨(R u29 Z1470 29),(R (R Z4827 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨(R Z2891 u128 128),Z7050,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z4038 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4901 u8 8) u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2357 109),Z6390,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3052,Z7235,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3081,Z7276,(R u65 Z22 65)⟩,⟨Z1101,Z4174,Z1101,Z1101⟩,⟨Z1786,(R (R Z5227 u79 79) u103 103),Z1786,Z1786⟩,⟨(R u64 Z2441 64),Z6486,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z255,Z3372,Z7506,Z255⟩,⟨(R u84 Z1234 84),Z4506,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1966,Z5506,Z1966,Z1966⟩,⟨(R u113 Z2613 113),Z6762,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z513 12),Z3620,Z7680,(R u12 Z513 12)⟩,⟨Z1390,(R (R Z4762 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2174,Z5771,Z2174,Z2174⟩,⟨Z2797,Z6919,Z2797,Z2797⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3860,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z4849 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2271,Z6134,Z2271,Z2271⟩,⟨Z2973,Z7091,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3158,Z7325,(R u65 Z63 65)⟩,⟨Z1143,(R Z4235 u79 79),Z1143,Z1143⟩,⟨Z1828,(R Z5268 u79 79),Z1828,Z1828⟩,⟨(R u49 Z2494 49),Z6586,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3460,Z7535,(R Z295 u72 72)⟩,⟨(R u93 Z1292 93),(R Z4559 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2001,(R Z5563 u103 103),Z2001,Z2001⟩,⟨Z2665,Z6818,Z2665,Z2665⟩⟩,⟨⟨(R u12 Z569 12),Z3689,Z7725,(R u12 Z569 12)⟩,⟨Z1410,(R (R (R Z4781 u8 8) u72 72) u79 79),Z1410,Z1410⟩,⟨Z2209,(R Z5835 u103 103),Z2209,Z2209⟩,⟨Z2846,Z6965,Z2846,Z2846⟩⟩,⟨⟨(R Z958 u20 20),(R (R (R Z3982 u8 8) u72 72) u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1533 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2302 45),Z6210,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2993,Z7150,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7351,(R u1 Z101 1)⟩,⟨Z1170,Z4371,Z1170,Z1170⟩,⟨Z1854,(R Z5298 u79 79),Z1854,Z1854⟩,⟨(R u49 Z2523 49),Z6662,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3506,Z7559,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1333,(R Z4635 u103 103),Z1333,Z1333⟩,⟨(R Z2056 u8 8),Z5660,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2719 113),Z6849,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3735,Z7798,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1441 84),(R (R Z4814 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2229,Z5986,Z2229,Z2229⟩,⟨Z2870,Z7017,Z2870,Z2870⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4015 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z4885 u8 8) u72 72),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2329,Z6286,Z2329,Z2329⟩,⟨(R u127 Z3030 127),Z7207,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3318,Z7381,(R u12 Z150 12)⟩,⟨Z1198,Z4442,Z1198,Z1198⟩,⟨(R u109 Z1905 109),Z5462,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2575,Z6726,Z2575,Z2575⟩⟩,⟨⟨Z466,Z3574,Z7653,Z466⟩,⟨Z1358,Z4710,Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z5723,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2772,Z6872,Z2772,Z2772⟩⟩,⟨⟨(R Z747 u16 16),Z3794,Z7828,(R Z747 u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z4831 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2248,Z6066,Z2248,Z2248⟩,⟨(R u113 Z2921 113),Z7056,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4123 u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u98 Z1751 98),Z5105,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u109 Z2361 109),Z6414,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3057 64),Z7243,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3088,Z7284,(R u65 Z28 65)⟩,⟨Z1111,(R Z4194 u79 79),Z1111,Z1111⟩,⟨Z1800,(R Z5244 u79 79),Z1800,Z1800⟩,⟨Z2466,Z6506,Z2466,Z2466⟩⟩,⟨⟨(R Z268 u8 8),Z3384,Z7510,(R Z268 u8 8)⟩,⟨Z1242,(R Z4523 u103 103),Z1242,Z1242⟩,⟨Z1974,Z5527,Z1974,Z1974⟩,⟨(R u113 Z2617 113),Z6771,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3649,Z7700,(R u12 Z522 12)⟩,⟨Z1395,(R (R (R Z4769 u8 8) u72 72) u79 79),Z1395,Z1395⟩,⟨Z2178,Z5776,Z2178,Z2178⟩,⟨(R u127 Z2815 127),Z6946,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z905 u20 20),Z3873,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1505 29),(R (R Z4853 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2279,Z6150,Z2279,Z2279⟩,⟨Z2979,Z7105,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3183,Z7336,(R u65 Z67 65)⟩,⟨Z1147,Z4314,Z1147,Z1147⟩,⟨Z1838,(R Z5273 u79 79),Z1838,Z1838⟩,⟨(R u113 Z2506 113),Z6606,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3465,Z7541,(R Z299 u72 72)⟩,⟨Z1307,Z4575,Z1307,Z1307⟩,⟨Z2031,Z5595,Z2031,Z2031⟩,⟨Z2671,Z6823,Z2671,Z2671⟩⟩,⟨⟨(R u12 Z579 12),Z3708,Z7773,(R u12 Z579 12)⟩,⟨Z1414,(R (R Z4801 u8 8) u72 72),Z1414,Z1414⟩,⟨Z2213,Z5864,Z2213,Z2213⟩,⟨(R u64 Z2851 64),Z6975,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z3994 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1552,(R (R Z4871 u8 8) u72 72),Z1552,Z1552⟩,⟨(R u45 Z2312 45),Z6242,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2997,Z7156,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3277 64),Z7365,(R u65 Z115 65)⟩,⟨Z1175,(R Z4390 u103 103),Z1175,Z1175⟩,⟨(R u98 Z1858 98),Z5418,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2529 49),Z6681,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3536,Z7607,(R u1 Z414 1)⟩,⟨Z1343,Z4655,Z1343,Z1343⟩,⟨(R (R Z2078 u72 72) u103 103),Z5676,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2734,Z6854,Z2734,Z2734⟩⟩,⟨⟨(R Z694 u16 16),Z3741,Z7805,(R Z694 u16 16)⟩,⟨(R u84 Z1448 84),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2233,Z6006,Z2233,Z2233⟩,⟨Z2878,Z7024,Z2878,Z2878⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4023 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1627 u16 16),(R (R Z4890 u8 8) u72 72),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2333 45),Z6366,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3034,Z7218,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3327,Z7386,(R u84 Z183 84)⟩,⟨Z1203,Z4458,Z1203,Z1203⟩,⟨Z1940,Z5469,Z1940,Z1940⟩,⟨(R u49 Z2579 49),Z6742,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3585,Z7657,(R u12 Z475 12)⟩,⟨Z1365,Z4722,Z1365,Z1365⟩,⟨(R Z2157 u34 34),Z5734,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2776,Z6885,Z2776,Z2776⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z3800,Z7835,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1484 93),(R (R Z4835 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2252 12),Z6082,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2934 113),Z7062,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z1040 84),Z4139,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u98 Z1755 98),Z5135,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u109 Z2365 109),Z6430,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3061,Z7259,Z3061,Z3061⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3067,Z7266,(R u1 Z6 1)⟩,⟨(R u93 Z1076 93),Z4151,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5168 u103 103),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u45 Z2393 45),Z6458,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3341,Z7493,(R u65 Z221 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4487,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1953,(R Z5484 u103 103),Z1953,Z1953⟩,⟨(R u49 Z2590 49),Z6752,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3594,Z7663,(R Z506 u76 76)⟩,⟨Z1377,(R (R Z4755 u8 8) u72 72),Z1377,Z1377⟩,⟨(R Z2162 u34 34),Z5744,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2781,Z6896,Z2781,Z2781⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3843,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1490 93),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2258 12),Z6107,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2959,Z7083,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3099 u128 128),Z7311,(R u1 Z36 1)⟩,⟨Z1120,(R Z4211 u79 79),Z1120,Z1120⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5253 u79 79),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u80 Z2476 80),Z6522,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z282,Z3434,Z7518,Z282⟩,⟨(R u29 Z1260 29),Z4539,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1987,Z5540,Z1987,Z1987⟩,⟨(R Z2651 u20 20),Z6797,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3674,Z7710,(R (R Z560 u76 76) u79 79)⟩,⟨Z1403,(R (R (R Z4774 u8 8) u72 72) u79 79),Z1403,Z1403⟩,⟨Z2189,(R Z5794 u103 103),Z2189,Z2189⟩,⟨(R u127 Z2828 127),Z6952,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u84 Z921 84),Z3881,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1510 29),(R (R Z4859 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2291 u76 76),Z6178,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2986,Z7122,Z2986,Z2986⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3208 u125 125) u128 128),Z7341,Z88⟩,⟨Z1154,Z4350,Z1154,Z1154⟩,⟨(R u98 Z1847 98),(R Z5281 u79 79),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2512 113),Z6630,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3493,Z7547,(R Z321 u8 8)⟩,⟨Z1317,Z4599,Z1317,Z1317⟩,⟨Z2038,Z5636,Z2038,Z2038⟩,⟨Z2681,Z6830,Z2681,Z2681⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3718,Z7780,(R (R u12 Z588 12) u16 16)⟩,⟨(R u12 Z1423 12),(R (R Z4806 u8 8) u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2219,Z5954,Z2219,Z2219⟩,⟨Z2856,Z6983,Z2856,Z2856⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4006 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u29 Z1564 29),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2318 109),Z6265,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3020 u63 63),Z7179,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3282 64),Z7372,(R u65 Z126 65)⟩,⟨Z1187,Z4415,Z1187,Z1187⟩,⟨Z1863,Z5436,Z1863,Z1863⟩,⟨(R u113 Z2552 113),Z6713,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3547,Z7621,(R u65 Z441 65)⟩,⟨Z1350,Z4679,Z1350,Z1350⟩,⟨Z2083,Z5694,Z2083,Z2083⟩,⟨Z2762,Z6861,Z2762,Z2762⟩⟩,⟨⟨(R u80 Z711 80),Z3761,Z7815,(R u80 Z711 80)⟩,⟨(R Z1462 u76 76),(R (R Z4823 u8 8) u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2238,Z6030,Z2238,Z2238⟩,⟨(R Z2888 u128 128),Z7042,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4033 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u80 Z1649 80),(R (R Z4896 u8 8) u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2338 45),Z6378,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u127 Z3043 127),Z7229,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3072,Z7272,(R u65 Z19 65)⟩,⟨Z1091,Z4163,Z1091,Z1091⟩,⟨Z1774,(R Z5212 u79 79),Z1774,Z1774⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6474,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3357,Z7503,(R u65 Z239 65)⟩,⟨Z1229,Z4498,Z1229,Z1229⟩,⟨(R u98 Z1961 98),Z5501,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u113 Z2604 113),Z6757,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z510,Z3615,Z7671,Z510⟩,⟨Z1384,(R (R Z4759 u8 8) u72 72),Z1384,Z1384⟩,⟨(R u98 Z2171 98),Z5750,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2785,Z6909,Z2785,Z2785⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3855,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1496 93),(R (R Z4845 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2263,Z6118,Z2263,Z2263⟩,⟨Z2967,Z7088,Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3103 u128 128),Z7315,(R u1 Z41 1)⟩,⟨Z1137,(R (R Z4223 u79 79) u103 103),Z1137,Z1137⟩,⟨Z1825,(R Z5264 u79 79),Z1825,Z1825⟩,⟨(R u49 Z2491 49),Z6578,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z292,Z3455,Z7532,Z292⟩,⟨(R u93 Z1281 93),Z4547,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1998,Z5555,Z1998,Z1998⟩,⟨Z2659,Z6806,Z2659,Z2659⟩⟩,⟨⟨(R Z564 u79 79),Z3682,Z7718,(R Z564 u79 79)⟩,⟨Z1407,(R (R (R Z4778 u8 8) u72 72) u79 79),Z1407,Z1407⟩,⟨Z2198,(R Z5821 u103 103),Z2198,Z2198⟩,⟨Z2841,Z6959,Z2841,Z2841⟩⟩,⟨⟨Z934,Z3935,Z934,Z934⟩,⟨(R u93 Z1530 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2297 45),Z6198,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,Z7138,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7347,(R u1 Z92 1)⟩,⟨Z1165,Z4358,Z1165,Z1165⟩,⟨Z1851,(R (R Z5288 u79 79) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2519 113),Z6646,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3501,Z7553,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1327,Z4615,Z1327,Z1327⟩,⟨(R Z2053 u8 8),Z5656,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u113 Z2708 113),Z6834,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3724,Z7789,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1432 12),(R (R Z4810 u8 8) u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2223,Z5974,Z2223,Z2223⟩,⟨(R u64 Z2860 64),Z7003,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4011 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1581 93),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2324 109),Z6274,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 Z3026 127),Z7202,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 (R Z3286 u63 63) 64),Z7378,(R u65 Z130 65)⟩,⟨Z1195,Z4431,Z1195,Z1195⟩,⟨(R u45 Z1873 45),Z5457,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6722,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z455,Z3566,Z7637,Z455⟩,⟨Z1355,Z4695,Z1355,Z1355⟩,⟨(R u109 Z2115 109),(R Z5717 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2769,Z6867,Z2769,Z2769⟩⟩,⟨⟨Z741,Z3767,Z7823,Z741⟩,⟨(R u29 Z1472 29),(R (R Z4828 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2243,Z6050,Z2243,Z2243⟩,⟨(R Z2892 u128 128),Z7051,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u84 Z1033 84),(R (R Z4039 u8 8) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5065 u79 79) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2358 109),Z6394,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3053 64),Z7239,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3082,Z7278,(R u65 Z24 65)⟩,⟨Z1106,Z4175,Z1106,Z1106⟩,⟨Z1788,(R Z5233 u79 79),Z1788,Z1788⟩,⟨(R u64 Z2449 64),Z6498,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z256,Z3373,Z7507,Z256⟩,⟨Z1236,Z4507,Z1236,Z1236⟩,⟨(R u98 Z1967 98),Z5521,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2614 113),Z6767,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z515 12),Z3642,Z7697,(R u12 Z515 12)⟩,⟨Z1392,(R (R Z4764 u8 8) u72 72),Z1392,Z1392⟩,⟨Z2175,Z5772,Z2175,Z2175⟩,⟨Z2803,Z6920,Z2803,Z2803⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3861,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),(R (R Z4850 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2273,Z6138,Z2273,Z2273⟩,⟨Z2975,Z7092,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3169 64),Z7332,(R u65 Z64 65)⟩,⟨Z1144,(R Z4239 u79 79),Z1144,Z1144⟩,⟨Z1835,(R (R Z5269 u79 79) u103 103),Z1835,Z1835⟩,⟨(R u49 Z2497 49),Z6590,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3462,Z7536,(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),Z4563,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2002,Z5581,Z2002,Z2002⟩,⟨(R u84 Z2667 84),Z6820,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u12 Z573 12),Z3691,Z7769,(R u12 Z573 12)⟩,⟨Z1411,(R (R (R Z4782 u8 8) u72 72) u79 79),Z1411,Z1411⟩,⟨Z2210,Z5847,Z2210,Z2210⟩,⟨Z2847,Z6966,Z2847,Z2847⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z3983 u8 8) u72 72) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1534 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2303 45),Z6214,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2994,Z7152,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 (R Z3263 u125 125) 127),Z7362,(R u1 Z102 1)⟩,⟨Z1171,Z4379,Z1171,Z1171⟩,⟨(R u98 Z1855 98),(R Z5307 u79 79),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u49 Z2524 49),Z6666,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3527,Z7569,(R (R Z352 u79 79) u103 103)⟩,⟨Z1335,(R Z4639 u103 103),Z1335,Z1335⟩,⟨Z2067,Z5661,Z2067,Z2067⟩,⟨(R u113 Z2720 113),Z6850,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3737,Z7801,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1443,(R (R Z4815 u8 8) u72 72),Z1443,Z1443⟩,⟨Z2230,Z5994,Z2230,Z2230⟩,⟨Z2872,Z7019,Z2872,Z2872⟩⟩,⟨⟨(R u84 Z1021 84),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z4886 u8 8) u72 72),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2330 45),Z6350,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 Z3031 127),Z7208,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3319,Z7383,(R u12 Z156 12)⟩,⟨Z1199,Z4447,Z1199,Z1199⟩,⟨(R u109 Z1906 109),Z5464,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2576 49),Z6729,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z470 12),Z3575,Z7654,(R u12 Z470 12)⟩,⟨Z1359,Z4711,Z1359,Z1359⟩,⟨(R Z2133 u97 97),(R Z5728 u103 103),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2773,Z6874,Z2773,Z2773⟩⟩,⟨⟨(R Z748 u16 16),Z3795,Z7830,(R Z748 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z4832 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2249 12),Z6070,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2927 113),Z7057,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z1037 84),Z4130,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u98 Z1752 98),Z5116,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u109 Z2362 109),Z6418,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3058 64),Z7245,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3092,Z7285,(R u65 Z29 65)⟩,⟨Z1112,(R Z4199 u79 79),Z1112,Z1112⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5245 u79 79),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u80 Z2468 80),Z6507,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R Z269 u8 8),Z3385,Z7513,(R Z269 u8 8)⟩,⟨(R u84 Z1245 84),Z4527,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1978,Z5528,Z1978,Z1978⟩,⟨Z2628,Z6772,Z2628,Z2628⟩⟩,⟨⟨Z524,Z3651,Z7703,Z524⟩,⟨Z1396,(R (R (R Z4770 u8 8) u72 72) u79 79),Z1396,Z1396⟩,⟨(R u98 Z2179 98),Z5777,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2817,Z6947,Z2817,Z2817⟩⟩,⟨⟨(R Z906 u20 20),Z3874,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1506 29),(R (R Z4854 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2280,Z6154,Z2280,Z2280⟩,⟨Z2982,Z7107,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3202,Z7337,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1148,Z4318,Z1148,Z1148⟩,⟨(R Z1839 u34 34),(R Z5274 u79 79),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2507 113),Z6610,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3467,Z7542,Z300⟩,⟨Z1309,Z4583,Z1309,Z1309⟩,⟨Z2032,Z5596,Z2032,Z2032⟩,⟨(R u84 Z2672 84),Z6824,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u12 Z580 12),Z3710,Z7774,(R u12 Z580 12)⟩,⟨(R u12 Z1416 12),(R (R Z4802 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2214,Z5866,Z2214,Z2214⟩,⟨Z2852,Z6976,Z2852,Z2852⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z3995 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1553,(R (R Z4872 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u109 Z2313 109),Z6246,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2998,Z7160,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3278 64),Z7367,(R u65 Z116 65)⟩,⟨Z1180,Z4395,Z1180,Z1180⟩,⟨(R u98 Z1859 98),Z5419,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2531 49),Z6682,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3540,Z7610,(R u1 Z415 1)⟩,⟨Z1346,Z4659,Z1346,Z1346⟩,⟨(R (R Z2079 u72 72) u103 103),Z5678,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2748,Z6856,Z2748,Z2748⟩⟩,⟨⟨(R Z695 u16 16),Z3756,Z7806,(R Z695 u16 16)⟩,⟨(R u84 Z1450 84),(R (R Z4819 u8 8) u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2234,Z6010,Z2234,Z2234⟩,⟨Z2879,Z7028,Z2879,Z2879⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4026 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u80 Z1638 80),(R (R Z4891 u8 8) u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2334 45),Z6369,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3035,Z7219,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3333,Z7390,(R (R Z189 u72 72) u76 76)⟩,⟨Z1205,Z4459,Z1205,Z1205⟩,⟨(R Z1945 u34 34),Z5471,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u49 Z2586 49),Z6743,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z478,Z3586,Z7658,Z478⟩,⟨Z1368,Z4723,Z1368,Z1368⟩,⟨(R Z2158 u34 34),Z5735,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2777,Z6887,Z2777,Z2777⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z3808,Z7840,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1485 93),(R (R Z4836 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2253,Z6086,Z2253,Z2253⟩,⟨(R u113 Z2939 113),Z7063,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z1041 84),Z4142,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u98 Z1756 98),Z5141,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2382,Z6434,Z2382,Z2382⟩,⟨(R u64 Z3063 64),Z7260,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3069 64),Z7267,(R u1 Z7 1)⟩,⟨(R u93 Z1077 93),Z4155,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5174,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u45 Z2395 45),Z6462,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3351,Z7494,(R u65 Z226 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4490,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u98 Z1956 98),(R Z5485 u103 103),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u49 Z2591 49),Z6753,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3595,Z7665,(R Z507 u76 76)⟩,⟨Z1380,(R (R Z4756 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u98 Z2164 98),Z5745,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2782,Z6898,Z2782,Z2782⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3847,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1491 93),(R (R Z4842 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u12 Z2260 12),Z6113,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2962,Z7084,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3100 u128 128),Z7312,(R u1 Z37 1)⟩,⟨Z1125,(R Z4214 u79 79),Z1125,Z1125⟩,⟨Z1818,(R Z5254 u79 79),Z1818,Z1818⟩,⟨(R u80 Z2479 80),Z6526,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z283,Z3451,Z7519,Z283⟩,⟨(R u29 Z1261 29),Z4542,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1990,Z5545,Z1990,Z1990⟩,⟨(R Z2652 u20 20),Z6798,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3675,Z7712,(R (R Z561 u76 76) u79 79)⟩,⟨Z1404,(R (R (R Z4775 u8 8) u72 72) u79 79),Z1404,Z1404⟩,⟨Z2191,Z5811,Z2191,Z2191⟩,⟨(R u127 Z2831 127),Z6953,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u84 Z922 84),Z3887,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1527 93),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2292 u76 76),Z6182,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2987,Z7125,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3209 u125 125),Z7344,(R u1 Z89 1)⟩,⟨Z1155,Z4351,Z1155,Z1155⟩,⟨(R u98 Z1848 98),(R Z5282 u79 79),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2514 113),Z6634,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3495,Z7548,(R Z323 u8 8)⟩,⟨Z1321,Z4603,Z1321,Z1321⟩,⟨Z2042,Z5647,Z2042,Z2042⟩,⟨(R u49 Z2682 49),Z6831,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3719,Z7782,(R (R u12 Z590 12) u16 16)⟩,⟨(R u12 Z1425 12),(R (R Z4807 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2220,Z5958,Z2220,Z2220⟩,⟨(R u64 Z2857 64),Z6986,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z979,(R (R Z4007 u8 8) u72 72),Z979,Z979⟩,⟨(R u29 Z1565 29),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2319 109),Z6266,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3021 u63 63),Z7180,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3283 64),Z7374,(R u65 Z127 65)⟩,⟨Z1192,Z4422,Z1192,Z1192⟩,⟨Z1864,Z5441,Z1864,Z1864⟩,⟨(R u113 Z2553 113),Z6715,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3550,Z7625,(R u65 Z446 65)⟩,⟨Z1352,Z4683,Z1352,Z1352⟩,⟨(R u45 Z2084 45),Z5702,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2763,Z6863,Z2763,Z2763⟩⟩,⟨⟨(R u80 Z712 80),Z3762,Z7818,(R u80 Z712 80)⟩,⟨(R u29 Z1468 29),(R (R Z4824 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2239,Z6034,Z2239,Z2239⟩,⟨Z2889,Z7046,Z2889,Z2889⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z4034 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1654 u128 128),(R (R Z4898 u8 8) u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2339 45),Z6382,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u127 Z3044 127),Z7230,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3076,Z7273,(R u65 Z20 65)⟩,⟨Z1095,Z4167,Z1095,Z1095⟩,⟨Z1782,(R Z5216 u79 79),Z1782,Z1782⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6478,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z244,Z3359,Z7504,Z244⟩,⟨Z1231,Z4499,Z1231,Z1231⟩,⟨(R u98 Z1962 98),Z5503,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u113 Z2605 113),Z6758,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3616,Z7673,(R Z511 u76 76)⟩,⟨Z1385,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1385,Z1385⟩,⟨Z2172,(R Z5764 u103 103),Z2172,Z2172⟩,⟨Z2786,Z6910,Z2786,Z2786⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3856,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z4846 u8 8) u72 72),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2269,Z6122,Z2269,Z2269⟩,⟨Z2968,Z7089,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3104 u128 128),Z7317,(R u1 Z43 1)⟩,⟨Z1140,(R Z4227 u79 79),Z1140,Z1140⟩,⟨Z1826,(R Z5265 u79 79),Z1826,Z1826⟩,⟨(R u49 Z2492 49),Z6579,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z293,Z3456,Z7533,Z293⟩,⟨(R u93 Z1286 93),Z4555,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1999,Z5557,Z1999,Z1999⟩,⟨(R u84 Z2661 84),Z6813,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u12 Z567 12),Z3684,Z7721,(R u12 Z567 12)⟩,⟨Z1408,(R (R (R Z4779 u8 8) u72 72) u79 79),Z1408,Z1408⟩,⟨Z2199,(R Z5832 u103 103),Z2199,Z2199⟩,⟨Z2844,Z6962,Z2844,Z2844⟩⟩,⟨⟨Z936,(R (R Z3978 u8 8) u72 72),Z936,Z936⟩,⟨(R u93 Z1531 93),(R (R Z4864 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2298 45),Z6202,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2991,Z7142,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7348,(R u1 Z99 1)⟩,⟨Z1167,Z4359,Z1167,Z1167⟩,⟨Z1852,(R Z5295 u79 79),Z1852,Z1852⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6654,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3503,Z7554,(R (R Z349 u72 72) u103 103)⟩,⟨Z1328,(R Z4623 u103 103),Z1328,Z1328⟩,⟨(R Z2054 u8 8),Z5657,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u113 Z2713 113),Z6837,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3729,Z7794,(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1435 u20 20),(R (R Z4811 u8 8) u72 72),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2224,Z5978,Z2224,Z2224⟩,⟨Z2867,Z7004,Z2867,Z2867⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4013 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z4883 u8 8) u72 72),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2326 109),Z6278,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3028,Z7203,Z3028,Z3028⟩⟩⟩,⟨⟨⟨Z139,(R u64 (R Z3289 u63 63) 64),Z7379,Z139⟩,⟨Z1196,Z4435,Z1196,Z1196⟩,⟨(R u45 Z1885 45),Z5460,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2557 113),Z6724,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,Z3569,Z7638,Z459⟩,⟨Z1356,Z4699,Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z5721,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2770,Z6869,Z2770,Z2770⟩⟩,⟨⟨(R Z745 u16 16),Z3773,Z7824,(R Z745 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z4829 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2245,Z6054,Z2245,Z2245⟩,⟨Z2893,Z7054,Z2893,Z2893⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z4042 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u98 Z1749 98),Z5089,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u109 Z2359 109),Z6402,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3054,Z7240,Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3086,Z7280,(R u65 Z25 65)⟩,⟨Z1107,Z4179,Z1107,Z1107⟩,⟨Z1789,(R Z5237 u79 79),Z1789,Z1789⟩,⟨(R u64 Z2452 64),Z6499,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z264,Z3375,Z7508,Z264⟩,⟨(R u84 Z1238 84),Z4515,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u98 Z1968 98),Z5522,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2615 113),Z6768,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3645,Z7698,(R u12 Z518 12)⟩,⟨Z1393,(R (R Z4765 u8 8) u72 72),Z1393,Z1393⟩,⟨(R u98 Z2176 98),Z5774,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z2809 u63 63),Z6921,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z883,Z3866,Z883,Z883⟩,⟨(R u29 Z1503 29),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2274,Z6142,Z2274,Z2274⟩,⟨Z2976,Z7093,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u64 Z3170 64),Z7334,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1145,(R Z4243 u79 79),Z1145,Z1145⟩,⟨Z1836,(R Z5270 u79 79),Z1836,Z1836⟩,⟨(R u49 Z2500 49),Z6594,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3463,Z7539,(R Z297 u72 72)⟩,⟨(R u93 Z1299 93),Z4567,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2003,Z5584,Z2003,Z2003⟩,⟨Z2668,Z6821,Z2668,Z2668⟩⟩,⟨⟨(R u12 Z574 12),Z3694,Z7770,(R u12 Z574 12)⟩,⟨Z1412,(R (R Z4799 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2211,Z5854,Z2211,Z2211⟩,⟨(R u64 Z2849 64),Z6971,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z3990 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1535 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2304 45),Z6222,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2995,Z7153,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 Z3275 64),Z7363,(R u1 Z103 1)⟩,⟨Z1172,Z4383,Z1172,Z1172⟩,⟨(R u98 Z1856 98),(R Z5308 u79 79),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2526 49),Z6674,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z406,Z3528,Z7597,Z406⟩,⟨Z1336,(R Z4643 u103 103),Z1336,Z1336⟩,⟨Z2070,Z5669,Z2070,Z2070⟩,⟨(R u113 Z2726 113),Z6851,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z671,Z3738,Z7803,Z671⟩,⟨(R u84 Z1444 84),(R (R Z4816 u8 8) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2231,Z5998,Z2231,Z2231⟩,⟨Z2873,Z7020,Z2873,Z2873⟩⟩,⟨⟨(R u84 Z1022 84),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1606,(R (R Z4887 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u45 Z2331 45),Z6354,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 Z3032 127),Z7209,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3320,Z7384,(R (R Z164 u8 8) u20 20)⟩,⟨Z1200,Z4454,Z1200,Z1200⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z5465 u103 103),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2577 49),Z6732,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3578,Z7655,(R u12 Z471 12)⟩,⟨Z1360,Z4714,Z1360,Z1360⟩,⟨Z2136,(R Z5729 u103 103),Z2136,Z2136⟩,⟨Z2774,Z6875,Z2774,Z2774⟩⟩,⟨⟨Z750,Z3797,Z7833,Z750⟩,⟨(R u29 Z1479 29),(R (R Z4833 u8 8) u72 72),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2250,Z6074,Z2250,Z2250⟩,⟨(R u113 Z2928 113),Z7059,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z1038 84),Z4135,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u98 Z1753 98),Z5125,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u109 Z2363 109),Z6422,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3059 64),Z7257,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3093,Z7307,(R u65 Z31 65)⟩,⟨Z1114,(R Z4202 u79 79),Z1114,Z1114⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5247 u79 79),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u80 Z2470 80),Z6510,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R Z270 u8 8),Z3405,Z7514,(R Z270 u8 8)⟩,⟨(R Z1251 u72 72),Z4531,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1982,Z5530,Z1982,Z1982⟩,⟨Z2645,Z6773,Z2645,Z2645⟩⟩,⟨⟨Z528,Z3656,Z7706,Z528⟩,⟨Z1400,(R (R (R Z4771 u8 8) u72 72) u79 79),Z1400,Z1400⟩,⟨(R u98 Z2180 98),Z5784,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u127 Z2818 127),Z6948,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z907 u20 20),Z3875,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1507 29),(R (R Z4855 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2282,Z6158,Z2282,Z2282⟩,⟨Z2983,Z7111,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3205 u125 125) u128 128),Z7338,(R u65 Z69 65)⟩,⟨Z1149,Z4330,Z1149,Z1149⟩,⟨(R Z1844 u34 34),(R Z5275 u79 79),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2508 113),Z6614,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z315,Z3488,Z7543,Z315⟩,⟨Z1310,(R Z4590 u103 103),Z1310,Z1310⟩,⟨Z2033,Z5601,Z2033,Z2033⟩,⟨(R u84 Z2673 84),Z6825,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u12 Z581 12),Z3713,Z7776,(R u12 Z581 12)⟩,⟨Z1417,(R (R Z4803 u8 8) u72 72),Z1417,Z1417⟩,⟨Z2215,Z5869,Z2215,Z2215⟩,⟨Z2853,Z6977,Z2853,Z2853⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z3998 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1554 29),(R (R Z4873 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),Z6250,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z7165,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z3279 64),Z7368,(R u65 Z117 65)⟩,⟨Z1181,Z4403,Z1181,Z1181⟩,⟨(R u98 Z1860 98),Z5425,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2549 113),Z6683,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z429,Z3542,Z7613,Z429⟩,⟨Z1347,Z4663,Z1347,Z1347⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5681 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2749,Z6857,Z2749,Z2749⟩⟩,⟨⟨Z696,Z3758,Z7808,Z696⟩,⟨Z1452,(R (R Z4820 u8 8) u72 72),Z1452,Z1452⟩,⟨Z2235,Z6014,Z2235,Z2235⟩,⟨Z2882,Z7029,Z2882,Z2882⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4027 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u80 Z1640 80),(R (R Z4892 u8 8) u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2335 45),Z6370,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u127 Z3037 127),Z7220,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨Z194,Z3335,Z7489,Z194⟩,⟨Z1210,Z4471,Z1210,Z1210⟩,⟨(R Z1946 u34 34),Z5476,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u49 Z2587 49),Z6745,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z491,Z3589,Z7660,Z491⟩,⟨Z1369,(R (R (R Z4751 u8 8) u72 72) u79 79),Z1369,Z1369⟩,⟨Z2159,Z5736,Z2159,Z2159⟩,⟨Z2778,Z6892,Z2778,Z2778⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z3818,Z7844,(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1486 93),(R (R Z4838 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2254,Z6090,Z2254,Z2254⟩,⟨(R Z2942 u125 125),Z7065,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z1042,Z4143,Z1042,Z1042⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5144,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u45 Z2383 45),Z6438,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3064 64),Z7262,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40132 ok40132)
