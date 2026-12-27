import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523800663) (lf 6051162634893771505672) (lf 57349)) (node (lf 85837127663780156267462668) (lf 12214362166) (lf 1107986671322202144) (lf 85837127663780156267462668)) (node (lf 516157) (lf 15033172046) (lf 516157) (lf 516157)) (node (lf 5973401625) (lf 1008923972731666518) (lf 5973401625) (lf 5973401625))) (node (node (lf 1122313) (lf 3350935) (lf 9002902895471056437256) (lf 1122313)) (node (lf 1035923583015338118) (lf 918829986596020270) (lf 9076590809066900946982) (lf 1035923583015338118)) (node (lf 869299194305118384) (lf 783712101901647900) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8523604055) (lf 85221680873486) (lf 8523604055) (lf 8523604055))) (node (node (lf 783713206178758790) (lf 3440941) (lf 738668406630514702) (lf 783713206178758790)) (node (lf 105015240155279) (lf 98966247473176) (lf 9076897081329353392216) (lf 105015240155279)) (node (lf 100344827939109294114947084) (lf 123151745400872) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927719) (lf 138000520839200) (lf 7449927719) (lf 7449927719))) (node (node (lf 118209782210711) (lf 3539285) (lf 9076689878363098628116) (lf 118209782210711)) (node (lf 101716973625493) (lf 117659287601196) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 7822338320538517733428) (lf 64327403610133) (lf 64327403610133)) (node (lf 61030076637231) (lf 1130537658700693552) (lf 61030076637231) (lf 61030076637231)))) (node (node (node (lf 1335431) (lf 974937) (lf 666607513789169672) (lf 1335431)) (node (lf 999886538786652302) (lf 702645109250031640) (lf 1098997064119549984) (lf 999886538786652302)) (node (lf 1466523) (lf 16107159664) (lf 1466523) (lf 1466523)) (node (lf 123159866671256) (lf 738675560167014408) (lf 123159866671256) (lf 123159866671256))) (node (node (lf 1006739467) (lf 3260685) (lf 7231763265011608305676) (lf 1006739467)) (node (lf 11611234443) (lf 1008911880586788928) (lf 8707746005082144538672) (lf 11611234443)) (node (lf 46734412128261) (lf 774706002158518302) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013431976714764496) (lf 972862741193359374) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 83418980732527781374738436) (lf 3522869) (lf 8781388847497343172622) (lf 83418980732527781374738436)) (node (lf 62125695688749) (lf 98966515908636) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 7822284272944942678060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16108011748) (lf 138005219033120) (lf 16108011748) (lf 16108011748))) (node (node (lf 31337759301641) (lf 3408225) (lf 6125057705276382412822) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 11677974574) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771093) (lf 963870384271835190) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974385) (lf 972885282054144068) (lf 1974385) (lf 1974385)))) (node (node (node (lf 10000343173) (lf 1139548161054703836) (lf 882780298318970888) (lf 10000343173)) (node (lf 10625756967207516225560) (lf 954848888547205148) (lf 8707655926492527198244) (lf 10625756967207516225560)) (node (lf 12953559197) (lf 783709906502271000) (lf 12953559197) (lf 12953559197)) (node (lf 1826971) (lf 1130533257969762312) (lf 1826971) (lf 1826971))) (node (node (lf 9887652997285959254020) (lf 3326231) (lf 891789696731185164) (lf 9887652997285959254020)) (node (lf 97318390292621) (lf 954875276826345539) (lf 9076689898154307928120) (lf 97318390292621)) (node (lf 98531217821735768159698950) (lf 963857190132301854) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 1130512368053829652) (lf 1892581) (lf 1892581))) (node (node (lf 7822230220957885309074) (lf 3547567) (lf 9076870019049658892302) (lf 7822230220957885309074)) (node (lf 105564995961004) (lf 100066161770526) (lf 105564995961004) (lf 105564995961004)) (node (lf 62127843434573) (lf 1135001672554086444) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930605) (lf 828753601303609382) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84628054252200188107194376) (lf 3539315) (lf 8707800033984021921814) (lf 84628054252200188107194376)) (node (lf 9076653869361651925142) (lf 116560447045686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 954875276826345544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507191877809) (lf 1130533262130511942) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 2617368583) (lf 1024065) (lf 7231916385199915925512) (lf 2617368583)) (node (lf 125906229436549) (lf 86869874860062) (lf 8707755005684329529380) (lf 125906229436549)) (node (lf 8523341855) (lf 1134990677303214104) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 1130512367516958732) (lf 8389369885) (lf 8389369885))) (node (node (lf 25840603750411) (lf 3522847) (lf 7305703363693911605260) (lf 25840603750411)) (node (lf 26941189316623) (lf 13087260750) (lf 8781713136357328388164) (lf 26941189316623)) (node (lf 12101460473106039095364) (lf 1135006070465789992) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7852564549) (lf 882790749182656534) (lf 7852564549) (lf 7852564549))) (node (node (lf 84023517438318590189256710) (lf 3375437) (lf 7231862348601457147924) (lf 84023517438318590189256710)) (node (lf 33538930286629) (lf 13690830888) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 1008901980485697582) (lf 1728595) (lf 1728595)) (node (lf 132507057627309) (lf 1130538757541249062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 237595) (lf 3408255) (lf 828753594659684384) (lf 237595)) (node (lf 3825639465) (lf 639048) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 1135030259721961544) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852679253) (lf 1062968269717995608) (lf 7852679253) (lf 7852679253))))) (node (node (node (node (lf 548869) (lf 69826975031351) (lf 8781280757807751200776) (lf 548869)) (node (lf 990878240020267148) (lf 13691805772) (lf 1062957271447273504) (lf 990878240020267148)) (node (lf 417835) (lf 123159530176596) (lf 417835) (lf 417835)) (node (lf 5973385241) (lf 1135039055949430896) (lf 5973385241) (lf 5973385241))) (node (node (lf 9740205143286557491204) (lf 3547567) (lf 8781587002582412951560) (lf 9740205143286557491204)) (node (lf 31338833174565) (lf 963865983540813870) (lf 8707800042780114944038) (lf 31338833174565)) (node (lf 106115490054320) (lf 954848888547246108) (lf 106115490054320) (lf 106115490054320)) (node (lf 8523603999) (lf 1130494775464869902) (lf 8523603999) (lf 8523603999))) (node (node (lf 12013707411) (lf 3457327) (lf 891790796242812942) (lf 12013707411)) (node (lf 131403384971431) (lf 112160387203096) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323595) (lf 131949851967528) (lf 130306155323595) (lf 130306155323595)) (node (lf 1958119) (lf 138001863180320) (lf 1958119) (lf 1958119))) (node (node (lf 7896026205551489900690) (lf 3473751) (lf 9003074038853966594068) (lf 7896026205551489900690)) (node (lf 6936804533563976614036) (lf 11543756844) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 1080962875072053300) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 110621361578709332567834670) (lf 1130511270958104632) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 1089541) (lf 7852466233) (lf 8707529810309797806088) (lf 1089541)) (node (lf 18144022470681) (lf 963853888912908312) (lf 1108019656671526944) (lf 18144022470681)) (node (lf 9224227824150015983770) (lf 702645113209454616) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778323) (lf 1130500272620437512) (lf 778323) (lf 778323))) (node (node (lf 9597722763) (lf 3244303) (lf 5534689831825006821388) (lf 9597722763)) (node (lf 1417261) (lf 112155286896707) (lf 9002902917461288992816) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 7084369466302363254814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709958062288) (lf 1071941932995690510) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 99516339626131) (lf 3473719) (lf 7969741115451901263886) (lf 99516339626131)) (node (lf 35737416605737) (lf 112160655638556) (lf 35737416605737) (lf 35737416605737)) (node (lf 61028331806791) (lf 954857684640268332) (lf 61028331806791) (lf 61028331806791)) (node (lf 1925227) (lf 1130500274499485732) (lf 1925227) (lf 1925227))) (node (node (lf 31338296188949) (lf 3309923) (lf 7305649325995941199894) (lf 31338296188949)) (node (lf 93696104730989123407757334) (lf 112162266251316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 105561572573248) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211025) (lf 1071964473856475204) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 11074117765) (lf 9335178535360133824700) (lf 1062924286098145288) (lf 11074117765)) (node (lf 1351843) (lf 1134992876326379548) (lf 7231952429390097743908) (lf 1351843)) (node (lf 16980091061) (lf 7084369463003828371480) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 1107970729612066824) (lf 2056395) (lf 2056395))) (node (node (lf 95118293049483) (lf 3522841) (lf 1071933684510359564) (lf 95118293049483)) (node (lf 97318390243469) (lf 1135019264605519939) (lf 9002983986652628320312) (lf 97318390243469)) (node (lf 1035945575395639430) (lf 94562832187432) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876131) (lf 1130533258775068692) (lf 1876131) (lf 1876131))) (node (node (lf 1237015) (lf 3260741) (lf 6789077440436839301140) (lf 1237015)) (node (lf 131954281685164) (lf 10603839518) (lf 131954281685164) (lf 131954281685164)) (node (lf 53331750395977) (lf 819750798149206062) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630956) (lf 891803996086911014) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 101715094462601) (lf 3424633) (lf 9076870023447705403414) (lf 101715094462601)) (node (lf 1515577) (lf 138550679928886) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 112158642372680) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16174948529) (lf 1130537660177088582) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 4765048839) (lf 925761) (lf 9002803816279254106120) (lf 4765048839)) (node (lf 1026919682161262724) (lf 783720904101576748) (lf 7969930278730879074340) (lf 1026919682161262724)) (node (lf 12819292335) (lf 8265105198911463276568) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 972862741059141644) (lf 15101304989) (lf 15101304989))) (node (node (lf 43433863667727) (lf 3178789) (lf 8707745985290935238668) (lf 43433863667727)) (node (lf 34637770711055) (lf 1135023667417153620) (lf 9002947965552190685254) (lf 34637770711055)) (node (lf 99740291179273090748661770) (lf 963870381587218472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007269) (lf 936833944711200790) (lf 2007269) (lf 2007269))) (node (node (lf 118207768879251) (lf 3490125) (lf 8707601874500905631764) (lf 118207768879251)) (node (lf 64324987297813) (lf 15033172008) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 1008901982499110958) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 1130511270421233712) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1286299) (lf 3539327) (lf 882802288551657504) (lf 1286299)) (node (lf 4362543129) (lf 16107044936) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002144061472918) (lf 138546921832520) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852433461) (lf 1108015258624950299) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 135805928259798) (lf 6051171642093026263048) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 14362001443) (lf 1062958370958917664) (lf 1302559)) (node (lf 1548459) (lf 123159664394326) (lf 1548459) (lf 1548459)) (node (lf 123709622509781) (lf 1130480481410842632) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 9740205152083657170948) (lf 3227913) (lf 9002983960264349253640) (lf 9740205152083657170948)) (node (lf 31338833174537) (lf 963869282075697204) (lf 9076861025044543668262) (lf 31338833174537)) (node (lf 680003) (lf 85770363322396) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 1130504671069667342) (lf 1843297) (lf 1843297))) (node (node (lf 15944596496403) (lf 3211569) (lf 1107963581577822222) (lf 15944596496403)) (node (lf 8781505959783715651750) (lf 123155503644696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 783720898397323308) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577847527) (lf 138002668584992) (lf 16577847527) (lf 16577847527))) (node (node (lf 1253401) (lf 3359067) (lf 792716001010778134) (lf 1253401)) (node (lf 9002857885867424645268) (lf 11677532206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 7822284278442500816950) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192090799) (lf 1062950677531951160) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 4630585349) (lf 1040507) (lf 7674521149379438624776) (lf 4630585349)) (node (lf 53328528793625) (lf 774704902311346204) (lf 8707610890496253411364) (lf 53328528793625)) (node (lf 4094074925) (lf 711652312464211992) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 1130511267736879112) (lf 1827037) (lf 1827037))) (node (node (lf 13624270987) (lf 3178773) (lf 8707529812508821061644) (lf 13624270987)) (node (lf 59926672416805) (lf 116553870278723) (lf 8781623053369664536624) (lf 59926672416805)) (node (lf 1026932878448541828) (lf 819742002056183838) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942181) (lf 698140415546802196) (lf 942181) (lf 942181))) (node (node (lf 117108525703317) (lf 3309881) (lf 9002839848374808018958) (lf 117108525703317)) (node (lf 11216124826914795126824) (lf 123155772080156) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 61028197523471) (lf 918828887218683948) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 1130512369127571492) (lf 15906726059) (lf 15906726059))) (node (node (lf 48932092846101) (lf 3309933) (lf 9076536757075279380502) (lf 48932092846101)) (node (lf 105015777091735) (lf 123157382692916) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 954868682575216704) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584194609) (lf 1107993270875504708) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 13221798021) (lf 8523849825) (lf 7674584199774221926408) (lf 13221798021)) (node (lf 1351717) (lf 819741998096760862) (lf 9002839860469435924516) (lf 1351717)) (node (lf 1564735) (lf 954846689523990552) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 698140415009931276) (lf 6510321749) (lf 6510321749))) (node (node (lf 112711552966797) (lf 3473693) (lf 6493992581253686394892) (lf 112711552966797)) (node (lf 130303739076749) (lf 112163273293900) (lf 9002902928456405270596) (lf 130303739076749)) (node (lf 40136939708425) (lf 95662746484776) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 137998775877654) (lf 1892515) (lf 1892515))) (node (node (lf 47830836387863) (lf 3211591) (lf 738671705165398036) (lf 47830836387863)) (node (lf 92487031301390908245950482) (lf 131951999451166) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716473473078755400) (lf 95662746697774) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091627) (lf 972868789379727398) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 119307280490633) (lf 3219847) (lf 828752495148040224) (lf 119307280490633)) (node (lf 35737953558569) (lf 12885540928) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441748119) (lf 8456355912) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852679219) (lf 1130522267685158992) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 7674674271766769500168) (lf 13355786375)) (node (lf 88858040197222780681601030) (lf 918841537910636588) (lf 9076734923155465437220) (lf 88858040197222780681601030)) (node (lf 35737953509409) (lf 774704900767809564) (lf 35737953509409) (lf 35737953509409)) (node (lf 16980353229) (lf 1130534357749841932) (lf 16980353229) (lf 16980353229))) (node (node (lf 9961593105864873598982) (lf 3309861) (lf 9002983962463372509196) (lf 9961593105864873598982)) (node (lf 91277957943850287122169894) (lf 131949851967555) (lf 9076861042636729712710) (lf 91277957943850287122169894)) (node (lf 42336231399437) (lf 5235081256) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676933) (lf 1071941933532561430) (lf 15906676933) (lf 15906676933))) (node (node (lf 100615582834823) (lf 3539279) (lf 7231952420594004721684) (lf 100615582834823)) (node (lf 93091568025198314593222676) (lf 95669054717996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 864790092957876276) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 1130517867491098672) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1286173) (lf 10469531676) (lf 1062946276330831904) (lf 1286173)) (node (lf 101717107974297) (lf 116561923440716) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603593) (lf 116556688949326) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513980628) (lf 1099009161364930670) (lf 1135041812513980628) (lf 1135041812513980628))))) (node (node (node (node (lf 1335429) (lf 135805122822326) (lf 7969633025762309292040) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 16107044899) (lf 1062963868517138464) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 131956428636256) (lf 1564843) (lf 1564843)) (node (lf 123159866687700) (lf 1130484879457419272) (lf 123159866687700) (lf 123159866687700))) (node (node (lf 83572078723204) (lf 3457291) (lf 9076861008551869251592) (lf 83572078723204)) (node (lf 31339370061833) (lf 1080963973643788342) (lf 7969822198936891752496) (lf 31339370061833)) (node (lf 1728707) (lf 918821190502776862) (lf 1728707) (lf 1728707)) (node (lf 6510223393) (lf 891797947900542990) (lf 6510223393) (lf 6510223393))) (node (node (lf 46732801155093) (lf 3375413) (lf 7231862345302922264590) (lf 46732801155093)) (node (lf 8781505959233624260750) (lf 86871887822876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 7896017206044386557996) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781927) (lf 138004682096672) (lf 16577781927) (lf 16577781927))) (node (node (lf 48929945346069) (lf 3490139) (lf 936831191234117654) (lf 48929945346069)) (node (lf 31339772698647) (lf 117659421818926) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237829) (lf 1135007169977581622) (lf 121510599237829) (lf 121510599237829)) (node (lf 1080995317913796782) (lf 891820488761327684) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 2483200005) (lf 2056427) (lf 738665108095631368) (lf 2483200005)) (node (lf 53330676293661) (lf 85766739353628) (lf 7231916400593078714404) (lf 53330676293661)) (node (lf 8389107757) (lf 83567715876888) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 1130517864806744072) (lf 1810587) (lf 1810587))) (node (node (lf 24740957888523) (lf 3293461) (lf 6493929530858903093260) (lf 24740957888523)) (node (lf 90673421184014633310388236) (lf 112155421147171) (lf 7305793459875714990136) (lf 90673421184014633310388236)) (node (lf 47834058006599) (lf 86869874901022) (lf 47834058006599) (lf 47834058006599)) (node (lf 843843) (lf 792718756500865044) (lf 843843) (lf 843843))) (node (node (lf 117110136348821) (lf 3506491) (lf 7969885230639977381902) (lf 117110136348821)) (node (lf 106114751783085) (lf 10603528222) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644899552838074382) (lf 918828890439909420) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 1071946881670430756) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 48932092846089) (lf 3309935) (lf 9076626829067826954262) (lf 48932092846089)) (node (lf 135802505322663) (lf 105565330604086) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254343) (lf 9298239982621621616704) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107217) (lf 1130517868967493702) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1543577607) (lf 1040449) (lf 8707610875103090622472) (lf 1543577607)) (node (lf 88255274414891845003001860) (lf 963857187447791646) (lf 7969876235535350530084) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 918817895323631640) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 828747552983023628) (lf 8389369941) (lf 8389369941))) (node (node (lf 918828892453707914) (lf 3408159) (lf 7969732107153134878732) (lf 918828892453707914)) (node (lf 8707709976289488486540) (lf 131948912164931) (lf 9076734940747651481668) (lf 8707709976289488486540)) (node (lf 48933703852101) (lf 864790088797028392) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876069) (lf 792718756635082774) (lf 1876069) (lf 1876069))) (node (node (lf 47830836371475) (lf 3342663) (lf 1062930883167911956) (lf 47830836371475)) (node (lf 16308953267) (lf 11677319208) (lf 16308953267) (lf 16308953267)) (node (lf 16107839692) (lf 1135002771931070510) (lf 16107839692) (lf 16107839692)) (node (lf 132507057823949) (lf 1071947981182058534) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 972878684850667668) (lf 3506557) (lf 972867685371379744) (lf 972878684850667668)) (node (lf 3825655849) (lf 131954281152576) (lf 3825655849) (lf 3825655849)) (node (lf 119311441649815) (lf 1008923970718318664) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662515) (lf 1130534362313244752) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11208417415) (lf 3260675) (lf 8707745983091911983112) (lf 11208417415)) (node (lf 100617059360903) (lf 963877534184423468) (lf 9076770951952484466724) (lf 100617059360903)) (node (lf 96716463925156082222497824) (lf 85770363011100) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6510338135) (lf 1107962482402443276) (lf 6510338135) (lf 6510338135))) (node (node (lf 86871016292486) (lf 3227943) (lf 6051207674188580175886) (lf 86871016292486)) (node (lf 131403519221931) (lf 86871619387416) (lf 9076770976141740277840) (lf 131403519221931)) (node (lf 59928551661581) (lf 131948912115752) (lf 59928551661581) (lf 59928551661581)) (node (lf 15369543845) (lf 90170355646496) (lf 15369543845) (lf 15369543845))) (node (node (lf 118208171532435) (lf 3375445) (lf 7969876226739257507860) (lf 118208171532435)) (node (lf 134702322573461) (lf 11543314476) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158341) (lf 963869282075738164) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826572574767) (lf 1130533260654116912) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 33537050976269) (lf 13087637548) (lf 972878680487821344) (lf 33537050976269)) (node (lf 105565532897460) (lf 138552156323916) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288983) (lf 1135039055815114830) (lf 6510288983) (lf 6510288983)) (node (lf 1135041811574325428) (lf 5239505895649074839560) (lf 1135041811574325428) (lf 1135041811574325428)))))) (node (node (node (node (node (lf 90117) (lf 8523800631) (lf 6124949611188743929864) (lf 90117)) (node (lf 103914386137229) (lf 12885450816) (lf 891820483057057824) (lf 103914386137229)) (node (lf 499755) (lf 16107044942) (lf 499755) (lf 499755)) (node (lf 6510288981) (lf 9298240000213807661152) (lf 6510288981) (lf 6510288981))) (node (node (lf 22541666164741) (lf 3449251) (lf 9076689871766028861448) (lf 22541666164741)) (node (lf 1035927981061849222) (lf 918841538044854318) (lf 9076626837863919976486) (lf 1035927981061849222)) (node (lf 106115624304824) (lf 810733699665920028) (lf 106115624304824) (lf 106115624304824)) (node (lf 6376054815) (lf 137998239006734) (lf 6376054815) (lf 6376054815))) (node (node (lf 1543675923) (lf 3457325) (lf 792711602964267022) (lf 1543675923)) (node (lf 131404458762415) (lf 100065759117336) (lf 9076870070726705397868) (lf 131404458762415)) (node (lf 100344827939107644646129676) (lf 1135023662652096552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798663) (lf 101165472088096) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782145159) (lf 3359063) (lf 8707800032884510294036) (lf 118209782145159)) (node (lf 134702591025317) (lf 123156845821996) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 8265096207105371308084) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826438291535) (lf 1107982275759226928) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 1597575) (lf 974905) (lf 6493920521460625080328) (lf 1597575)) (node (lf 999903581552459926) (lf 83567716098072) (lf 1108004263508508704) (lf 999903581552459926)) (node (lf 2056371) (lf 16912466044) (lf 2056371) (lf 2056371)) (node (lf 778333) (lf 747682759421771784) (lf 778333) (lf 778333))) (node (node (lf 2885787659) (lf 3293453) (lf 7305550241306580729868) (lf 2885787659)) (node (lf 11745452171) (lf 1135012667535679552) (lf 9002893910262034235440) (lf 11745452171)) (node (lf 97926090784102505085681668) (lf 7527046288075924013086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976714764496) (lf 1130522263255973902) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 83418980840614172431630340) (lf 3359031) (lf 9002749776382260445198) (lf 83418980840614172431630340)) (node (lf 35737416622121) (lf 100066027552796) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707854109071898132620) (lf 864785694911365164) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1884388) (lf 747687708499165220) (lf 1884388) (lf 1884388))) (node (node (lf 48929945346057) (lf 3514795) (lf 6493992586751244533782) (lf 48929945346057)) (node (lf 93696104730989123407855654) (lf 100067638165556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 1008906380545622070) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584211053) (lf 1130522266879852612) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 11074084997) (lf 1139548161054703804) (lf 891787497707929608) (lf 11074084997)) (node (lf 10625756967207516209176) (lf 963856087936163868) (lf 8781442902787499622436) (lf 10625756967207516209176)) (node (lf 16980123837) (lf 7084360455804573614104) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 1071941932593037320) (lf 1728715) (lf 1728715))) (node (node (lf 9887797112474035109892) (lf 3375385) (lf 936825693675978764) (lf 9887797112474035109892)) (node (lf 130304007577771) (lf 963882476215304259) (lf 7969930289725995352120) (lf 130304007577771)) (node (lf 126458200121538) (lf 1134993975972691998) (lf 126458200121538) (lf 126458200121538)) (node (lf 1925349) (lf 936833944576983060) (lf 1925349) (lf 1925349))) (node (node (lf 7822230218758660702340) (lf 3178821) (lf 9076897040647423164430) (lf 7822230218758660702340)) (node (lf 131953275027628) (lf 105563719991326) (lf 131953275027628) (lf 131953275027628)) (node (lf 53331750412361) (lf 7084369475098456277038) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722466349) (lf 1130504672680280102) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84122774184073) (lf 3252619) (lf 8781587010278994346006) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 117659958689846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 1008918473160097864) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175177937) (lf 1071965573368102982) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 4764852231) (lf 8389533793) (lf 7305703361494888349704) (lf 4764852231)) (node (lf 810742502000967812) (lf 95668450738216) (lf 8781541981979301953572) (lf 810742502000967812)) (node (lf 12953575607) (lf 83571340066840) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 936833944040112140) (lf 15101305045) (lf 15101305045))) (node (node (lf 43432789794827) (lf 3244321) (lf 7969786150348663422988) (lf 43432789794827)) (node (lf 61026184060967) (lf 963886874261880899) (lf 9076861041537218084932) (lf 61026184060967)) (node (lf 12101460473106039078920) (lf 98964502642728) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7852564517) (lf 1130511268676403222) (lf 7852564517) (lf 7852564517))) (node (node (lf 84023517546404981246148614) (lf 3391821) (lf 7305649324896429572116) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 639016) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 954858786970566702) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590605) (lf 828759098861748272) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 253979) (lf 3441023) (lf 891803990382395424) (lf 253979)) (node (lf 3825639449) (lf 14227767368) (lf 3825639449) (lf 3825639449)) (node (lf 8191327264458147414166) (lf 123153758814280) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329415221) (lf 1071986464089030764) (lf 68727329415221) (lf 68727329415221))))) (node (node (node (node (lf 90119) (lf 113039213249465437307715638) (lf 9002641686692668473352) (lf 90119)) (node (lf 990895282651873428) (lf 639043) (lf 1107993268392067104) (lf 990895282651873428)) (node (lf 94905178124558540946620442) (lf 131955623329876) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288921) (lf 108862054031430) (lf 6510288921) (lf 6510288921))) (node (node (lf 9740205152082650513412) (lf 3383707) (lf 9002947931467330224136) (lf 9740205152082650513412)) (node (lf 22542605918217) (lf 1135002771931029550) (lf 8781623047872106397734) (lf 22542605918217)) (node (lf 565315) (lf 1008892084880998428) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 792718756098211854) (lf 15101321431) (lf 15101321431))) (node (node (lf 12013723795) (lf 3506479) (lf 936826793187606542) (lf 12013723795)) (node (lf 131404458746023) (lf 10201186328) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082829) (lf 138546921832488) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023655) (lf 108862053597216) (lf 2023655) (lf 2023655))) (node (node (lf 7896026202252887867526) (lf 3490135) (lf 9076861015148939018260) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 98967723868206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 1135006070600597556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 110620845065368920025317422) (lf 891813891691561016) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 872488965) (lf 729145) (lf 9076464691784659927048) (lf 872488965)) (node (lf 35736342749213) (lf 1080947480969371672) (lf 7305658340891777351716) (lf 35736342749213)) (node (lf 1548349) (lf 6715326495137909162008) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 828747552714588168) (lf 778315) (lf 778315))) (node (node (lf 11476770955) (lf 3260687) (lf 666609712812425228) (lf 11476770955)) (node (lf 24741897609229) (lf 5235081251) (lf 9076689893756261417008) (lf 24741897609229)) (node (lf 125908377247941) (lf 7896026205547059920926) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709823844560) (lf 1130534357884059662) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 117108525670547) (lf 3506487) (lf 7969786151448175050766) (lf 117108525670547)) (node (lf 62125695672361) (lf 10469621788) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523106831) (lf 963864884029227052) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449976939) (lf 828752501791981604) (lf 7449976939) (lf 7449976939))) (node (node (lf 48930482233365) (lf 3178861) (lf 7674584207470803320854) (lf 48930482233365)) (node (lf 101717107957927) (lf 12080234548) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 918839882334961728) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584210993) (lf 1130534361507938372) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 13221601413) (lf 8523800687) (lf 1071931485487104008) (lf 13221601413)) (node (lf 1368227) (lf 774708756708950046) (lf 7305739405685070168100) (lf 1368227)) (node (lf 12684992669) (lf 864774696573861912) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 1130538755527983112) (lf 1663131) (lf 1663131))) (node (node (lf 112710479093899) (lf 3375389) (lf 1098955282677235724) (lf 112710479093899)) (node (lf 130304007577765) (lf 1135019269370642508) (lf 9076861034940148318264) (lf 130304007577765)) (node (lf 1035945575395639430) (lf 918828887084204072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925351) (lf 1071941933398343700) (lf 1925351) (lf 1925351))) (node (node (lf 17044108140563) (lf 3293509) (lf 7305586274501646270484) (lf 17044108140563)) (node (lf 1466419) (lf 116558836432926) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 7822284274044454305838) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016382146554406048989228) (lf 1130512369261789222) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 119307280507017) (lf 3449251) (lf 9076897045045469675542) (lf 119307280507017)) (node (lf 31339772813353) (lf 12214845494) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038389123694614) (lf 117653516173384) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085498367919390896) (lf 1107994370387132486) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 9597689991) (lf 794689) (lf 9076590792574226530312) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 878297596391964716) (lf 8707800041680603316260) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 1134990677437808664) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 972854493581082636) (lf 14832804045) (lf 14832804045))) (node (node (lf 9961448981879698046982) (lf 3195173) (lf 7969885229540465754124) (lf 9961448981879698046982)) (node (lf 61027123585063) (lf 1080981565829988419) (lf 9076734941847163109446) (lf 61027123585063)) (node (lf 1053954476615417994) (lf 105557948629032) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1876165) (lf 1130517865746268182) (lf 1876165) (lf 1876165))) (node (node (lf 87421443301511) (lf 3359055) (lf 9002749779680795328532) (lf 87421443301511)) (node (lf 93089501971846011145191444) (lf 16107044904) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 7084369478396991160372) (lf 16309199059) (lf 16309199059)) (node (lf 8855504637150434525356) (lf 891809493645049904) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302683) (lf 3342721) (lf 891809487940616224) (lf 1302683)) (node (lf 3825541145) (lf 16912449608) (lf 3825541145) (lf 3825541145)) (node (lf 9076798001593970114710) (lf 1080976068271784012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329169461) (lf 1108015261108060268) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 1106053) (lf 135805928259766) (lf 6124958618387998687240) (lf 1106053)) (node (lf 18144022421519) (lf 14362001475) (lf 1071965570347876384) (lf 18144022421519)) (node (lf 1548443) (lf 131955757547606) (lf 1548443) (lf 1548443)) (node (lf 119311441764505) (lf 698136016694919176) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 83572078723204) (lf 3260681) (lf 9076770936559321677832) (lf 83572078723204)) (node (lf 31339370061861) (lf 1080962874132160564) (lf 9076897053841562697766) (lf 31339370061861)) (node (lf 1614019) (lf 783713199668396062) (lf 1614019) (lf 1614019)) (node (lf 6510288977) (lf 882790748645785614) (lf 6510288977) (lf 6510288977))) (node (node (lf 46731190509587) (lf 3244337) (lf 6125057700878335901710) (lf 46731190509587)) (node (lf 8781442908838841073806) (lf 131951596797976) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 810742495758942252) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911047) (lf 129752774836256) (lf 16040911047) (lf 16040911047))) (node (node (lf 18143619768341) (lf 3391835) (lf 828744798566613014) (lf 18143619768341)) (node (lf 1499191) (lf 112161863598126) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 864791192469504054) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192058031) (lf 1071957876786708536) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1409392645) (lf 1007731) (lf 7969669054559328321544) (lf 1409392645)) (node (lf 53330676293663) (lf 810737553593761820) (lf 9002758795676143108132) (lf 53330676293663)) (node (lf 4094074909) (lf 810731499300388888) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 891797947497889800) (lf 1810643) (lf 1810643))) (node (node (lf 13624500363) (lf 3195157) (lf 9002677717688710758412) (lf 13624500363)) (node (lf 59926672416781) (lf 117653516124227) (lf 9076770958549554233392) (lf 59926672416781)) (node (lf 1026937276495052932) (lf 864777995108745246) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 827459) (lf 85222083526676) (lf 827459) (lf 827459))) (node (node (lf 117110136316053) (lf 3391803) (lf 7305793436785970806798) (lf 117110136316053)) (node (lf 11216124835161333678124) (lf 131951865233436) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 100949364644900102929465414) (lf 7822338316140471222316) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 936838892849070116) (lf 16040943819) (lf 16040943819))) (node (node (lf 31338296188937) (lf 3162479) (lf 7969741119849947774998) (lf 31338296188937)) (node (lf 101717107859607) (lf 131953475846196) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 963875881829974080) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722499121) (lf 1130538759554515012) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 7231862348606289805445) (lf 8523849793) (lf 8707601867903835865096) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 86866250981406) (lf 9076626836764408348708) (lf 29140078370853)) (node (lf 4362592303) (lf 1080947480969412632) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 738675560435449868) (lf 6510321741) (lf 6510321741))) (node (node (lf 774704907278172292) (lf 3490077) (lf 7231862344203410636812) (lf 774704907278172292)) (node (lf 6936768500368374268044) (lf 116553870327875) (lf 9076689904751377694788) (lf 6936768500368374268044)) (node (lf 48933703852103) (lf 963865983540641832) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990891) (lf 738675561106538518) (lf 1990891) (lf 1990891))) (node (node (lf 30238247673863) (lf 3227975) (lf 828743699054985236) (lf 30238247673863)) (node (lf 12282405043) (lf 138549069316126) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353741) (lf 954858784151896110) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057873069) (lf 1130522264866586662) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 119309428007061) (lf 3416479) (lf 882795691481792544) (lf 119309428007061)) (node (lf 35737953558553) (lf 116561118134336) (lf 35737953558553) (lf 35737953558553)) (node (lf 122610110881991) (lf 1080980466318344264) (lf 122610110881991) (lf 122610110881991)) (node (lf 111830139851395719213236274) (lf 1062963871671484496) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 10134610055) (lf 3195139) (lf 7969822176946659196936) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 94568939372588) (lf 8707836070477622345764) (lf 88859811084653856798556166)) (node (lf 4362543153) (lf 918820090991149084) (lf 4362543153) (lf 4362543153)) (node (lf 14832738461) (lf 1098963530625744908) (lf 14832738461) (lf 14832738461))) (node (node (lf 96217938911371) (lf 3326245) (lf 9076770938758344933388) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 138546921832515) (lf 9076897071433748742214) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 116553870278696) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676901) (lf 1130534358420930582) (lf 15906676901) (lf 15906676901))) (node (node (lf 118207768879239) (lf 3178833) (lf 7305739396888977145876) (lf 118207768879239)) (node (lf 101716973740197) (lf 98967589650476) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 918833285130944564) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1957999) (lf 972874286937866288) (lf 1957999) (lf 1957999))) (node (node (lf 18143888187405) (lf 10603749406) (lf 1071953475719790624) (lf 18143888187405)) (node (lf 106115288719513) (lf 117661435084876) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973401685) (lf 117656200593486) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980596) (lf 1108016360619688046) (lf 1135041812513980596) (lf 1135041812513980596))))) (node (node (node (node (lf 1597573) (lf 1112522164304265398) (lf 8707502788712033533960) (lf 1597573)) (node (lf 105014031999119) (lf 16107044931) (lf 1071971067906097184) (lf 105014031999119)) (node (lf 1564827) (lf 138553498501216) (lf 1564827) (lf 1564827)) (node (lf 1008925627905638552) (lf 698140414741495816) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 10201669766) (lf 3178765) (lf 639588115048153100) (lf 10201669766)) (node (lf 3154485291) (lf 105557948653632) (lf 9002839867066505691184) (lf 3154485291)) (node (lf 1613893) (lf 86866653413406) (lf 1613893) (lf 1613893)) (node (lf 106389051217826615441096736) (lf 1130512367651176462) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 46731190509573) (lf 3391797) (lf 7305649321597894688782) (lf 46731190509573)) (node (lf 1450033) (lf 10469310492) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 810742499382820908) (lf 130305886822541) (lf 130305886822541)) (node (lf 15503777959) (lf 135247849324571) (lf 15503777959) (lf 15503777959))) (node (node (lf 18143619768329) (lf 3539291) (lf 972859988789952534) (lf 18143619768329)) (node (lf 65424767508519) (lf 123156980039726) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510599237781) (lf 100064014434358) (lf 121510599237781) (lf 121510599237781)) (node (lf 131957436268718) (lf 1130512371275055172) (lf 131957436268718) (lf 131957436268718)))) (node (node (node (lf 4630683653) (lf 2072701) (lf 747672307484590088) (lf 4630683653)) (node (lf 53330676293657) (lf 918820090991370268) (lf 7305703376888051138596) (lf 53330676293657)) (node (lf 8389107741) (lf 918817891967893528) (lf 8389107741) (lf 8389107741)) (node (lf 1827027) (lf 972862740790706184) (lf 1827027) (lf 1827027))) (node (node (lf 42333143932939) (lf 3162391) (lf 738667307118886924) (lf 42333143932939)) (node (lf 90673421238059478307651596) (lf 112161125417036) (lf 7674728341350577111096) (lf 90673421238059478307651596)) (node (lf 98530627489893313900199942) (lf 963857187447881758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843811) (lf 828747553519894548) (lf 843811) (lf 843811))) (node (node (lf 117110136283269) (lf 3522875) (lf 8781587005880947834894) (lf 117110136283269)) (node (lf 132503030849709) (lf 94568603549726) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 7896161321232462676012) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 1107975678689460260) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252200188107210772) (lf 3342703) (lf 7969876227838769135638) (lf 84628054252200188107210772)) (node (lf 135801968320663) (lf 12214403126) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 1080969472141819968) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107185) (lf 972886381565771846) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2617319431) (lf 8523751521) (lf 9002758780282980319240) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 1008895937332641822) (lf 8707745998485074772004) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 954846689524039704) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 882790748511567884) (lf 6241820701) (lf 6241820701))) (node (node (lf 7527046286980775231620) (lf 3440927) (lf 9002749775282748817420) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 138546787237955) (lf 8707836088069808390212) (lf 8707709974640019669132)) (node (lf 44535120437257) (lf 98960878764072) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 1130500273559961622) (lf 7852630117) (lf 7852630117))) (node (node (lf 47832446984211) (lf 3408201) (lf 1098959680723746836) (lf 47832446984211)) (node (lf 8929043885775664726162) (lf 12214255656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131956429430988) (lf 95665967923246) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057823917) (lf 1130534359494672422) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 972878684850667656) (lf 3539325) (lf 1062939679260966944) (lf 972878684850667656)) (node (lf 3825655833) (lf 138551351017536) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415255) (lf 1135024762163740744) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056519836713138) (lf 1098992668690514000) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355901063) (lf 3293443) (lf 9002893888271801679880) (lf 13355901063)) (node (lf 127005875364007) (lf 1135014320024813612) (lf 9076861023945032040484) (lf 127005875364007)) (node (lf 106115691389105) (lf 6641602571436743295004) (lf 106115691389105) (lf 106115691389105)) (node (lf 8523620447) (lf 698139315632504846) (lf 8523620447) (lf 8523620447))) (node (node (lf 95667109314694) (lf 3260711) (lf 7969669057857863204878) (lf 95667109314694)) (node (lf 105015240155303) (lf 10200875032) (lf 9076861048134287851600) (lf 105015240155303)) (node (lf 100344827939109294114947140) (lf 138546787188776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1892455) (lf 91269867290656) (lf 1892455) (lf 1892455))) (node (node (lf 118209782145171) (lf 3391829) (lf 8707745989688981749780) (lf 118209782145171)) (node (lf 103916265447589) (lf 112161729380396) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 1008905279020531764) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856700463) (lf 1071953478740197424) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 85837127537679366701088780) (lf 11678277678) (lf 1062950674377408544) (lf 85837127537679366701088780)) (node (lf 101717040857240) (lf 13691240524) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287348761) (lf 8265105231896812109908) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023543) (lf 5460866824533992112136) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 155653) (lf 7986667575) (lf 6493884492663606050824) (lf 155653)) (node (lf 121506572181645) (lf 589891) (lf 936856480001851424) (lf 121506572181645)) (node (lf 1007677) (lf 16912449614) (lf 1007677) (lf 1007677)) (node (lf 5973385289) (lf 1080987064327864416) (lf 5973385289) (lf 5973385289))) (node (node (lf 40134926082057) (lf 3482023) (lf 7969930263337716285448) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 95668451000366) (lf 8707745999584586399782) (lf 8486322024707295297670)) (node (lf 106115624304816) (lf 819740898920677404) (lf 106115624304816) (lf 106115624304816)) (node (lf 8523604047) (lf 738675560569667598) (lf 8523604047) (lf 8523604047))) (node (node (lf 82814444134824463330082835) (lf 3506477) (lf 828740400520101902) (lf 82814444134824463330082835)) (node (lf 131403519221903) (lf 105563317338136) (lf 9076897092324469669996) (lf 131403519221903)) (node (lf 100344827939109294114897932) (lf 116556688949288) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986798631) (lf 107756703186971) (lf 7986798631) (lf 7986798631))) (node (node (lf 6715326495144419672198) (lf 3408215) (lf 9002983966861419020308) (lf 6715326495144419672198)) (node (lf 134702591025301) (lf 131952938975276) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 9298167918430513791028) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438291503) (lf 1130538758212337712) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1204363) (lf 958553) (lf 6789068426640514777096) (lf 1204363)) (node (lf 999903581552459918) (lf 918817891968114712) (lf 1108015258624950304) (lf 999903581552459918)) (node (lf 1400987) (lf 702645109585575960) (lf 1400987) (lf 1400987)) (node (lf 761939) (lf 1130494775062216712) (lf 761939) (lf 761939))) (node (node (lf 5033271307) (lf 3162383) (lf 8781289767206029213708) (lf 5033271307)) (node (lf 15772016811) (lf 1135014321366990912) (lf 7969885249331675054128) (lf 15772016811)) (node (lf 97926681079912863791333380) (lf 783713201815928862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958095064) (lf 1062934733740933134) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 83418980840616371656237060) (lf 3408183) (lf 9076536752677232869390) (lf 83418980840616371656237060)) (node (lf 62125695688745) (lf 105563585773596) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707854107422429315212) (lf 918828887084433452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1966310) (lf 747687706351681572) (lf 1966310) (lf 1966310))) (node (node (lf 48932092846103) (lf 3162467) (lf 6789140491931134230550) (lf 48932092846103)) (node (lf 93696104730989123407855638) (lf 105565196386356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 1080969471201968192) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946257) (lf 1062957274601717828) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 13221568645) (lf 1139548161054572732) (lf 936823494652723208) (lf 13221568645)) (node (lf 303139) (lf 1008895937198424092) (lf 9002803831672416895012) (lf 303139)) (node (lf 12685058221) (lf 810731500642664472) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 1130534357481406472) (lf 2056403) (lf 2056403))) (node (node (lf 9887797121270128132100) (lf 3408153) (lf 972854491231813644) (lf 9887797121270128132100)) (node (lf 130303739125901) (lf 1080976068271767619) (lf 9002947957855609290808) (lf 130303739125901)) (node (lf 117661100425350) (lf 783720896249823272) (lf 117661100425350) (lf 117661100425350)) (node (lf 1990885) (lf 1130517865612050452) (lf 1990885) (lf 1990885))) (node (node (lf 7822230220957683957892) (lf 3195205) (lf 675621310113693716) (lf 7822230220957683957892)) (node (lf 1080969475564880044) (lf 10603790366) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843434569) (lf 819750794927980590) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792233005) (lf 882796796832153638) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 101715094462613) (lf 3309943) (lf 9076770944255903072278) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 123157516910646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 1080976068271767624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175177905) (lf 1130534361642156102) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 2617434119) (lf 8389402689) (lf 7969786148149640167432) (lf 2617434119)) (node (lf 1026919682631049378) (lf 107214061027368) (lf 9002902910864219226148) (lf 1026919682631049378)) (node (lf 12953575599) (lf 7896161310237346398232) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 1130517865075179532) (lf 15101305037) (lf 15101305037))) (node (node (lf 43433863536651) (lf 3277089) (lf 9076626823570268815372) (lf 43433863536651)) (node (lf 61026184060943) (lf 1080980466318344259) (lf 7969930297422576746566) (lf 61026184060943)) (node (lf 1663051) (lf 100060390408232) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 891797948437413910) (lf 6778560549) (lf 6778560549))) (node (node (lf 84023517546408279848181766) (lf 3440973) (lf 7674584206371291693076) (lf 84023517546408279848181766)) (node (lf 64325255864357) (lf 14227767336) (lf 64325255864357) (lf 64325255864357)) (node (lf 7718215763) (lf 963865986225324078) (lf 7718215763) (lf 7718215763)) (node (lf 139104127393965) (lf 1130504673351368752) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 221203) (lf 3473791) (lf 1107976775717404704) (lf 221203)) (node (lf 35737953443865) (lf 14362001480) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798002144061571222) (lf 1135039055815114824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566549) (lf 1130534364192292972) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 155655) (lf 135805995245751) (lf 9076428662987640897544) (lf 155655)) (node (lf 990895282651873420) (lf 1597518) (lf 936857579513495584) (lf 990895282651873420)) (node (lf 1564861) (lf 138552693194836) (lf 1564861) (lf 1564861)) (node (lf 5973286937) (lf 130852286586990) (lf 5973286937) (lf 5973286937))) (node (node (lf 79791760605869319544422404) (lf 3178761) (lf 9076734907762302648328) (lf 79791760605869319544422404)) (node (lf 31339370061863) (lf 1135014320159031342) (lf 9002983976757023670310) (lf 31339370061863)) (node (lf 581699) (lf 85770363273244) (lf 581699) (lf 581699)) (node (lf 15101321375) (lf 1130500273023090702) (lf 15101321375) (lf 15101321375))) (node (node (lf 14161207443) (lf 3522863) (lf 972855590743441422) (lf 14161207443)) (node (lf 131403384938639) (lf 116558433779736) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 6641611587432091074604) (lf 112713566560397) (lf 112713566560397)) (node (lf 1892551) (lf 138001997414432) (lf 1892551) (lf 1892551))) (node (node (lf 7896026205551489900678) (lf 3539287) (lf 9076897043945958047764) (lf 7896026205551489900678)) (node (lf 9002839869819446395028) (lf 100067235512366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 864791188845625398) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 110621361578709332567638062) (lf 1130512370469748792) (lf 110621361578709332567638062) (lf 110621361578709332567638062)))) (node (node (node (lf 1409359877) (lf 1693418338862694456) (lf 675614713043927048) (lf 1409359877)) (node (lf 53328528793629) (lf 1134990677303123992) (lf 7674593222366639472676) (lf 53328528793629)) (node (lf 4362575925) (lf 711652308840333336) (lf 4362575925) (lf 4362575925)) (node (lf 680011) (lf 1130504670667014152) (lf 680011) (lf 680011))) (node (node (lf 13624254603) (lf 3293455) (lf 6124985642184786214924) (lf 13624254603)) (node (lf 59926403964965) (lf 10939383880) (lf 9076734929752535203888) (lf 59926403964965)) (node (lf 1026937276964839618) (lf 8855256897381701435422) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 843877) (lf 1107970730014720014) (lf 843877) (lf 843877))) (node (node (lf 86321931657349) (lf 3522871) (lf 8781442890692871716878) (lf 86321931657349)) (node (lf 62126769446957) (lf 116558702215196) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028331806735) (lf 1135001672419442732) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 882795697320525860) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759285257) (lf 3195245) (lf 7969732112650693017622) (lf 31337759285257)) (node (lf 101717107957911) (lf 116560312827956) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 954868679756595264) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856716849) (lf 1098986071620747332) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 11074183301) (lf 115457101795695841518534718) (lf 1107960283042938888) (lf 11074183301)) (node (lf 1400995) (lf 878296495940796446) (lf 7674674287159932289060) (lf 1400995)) (node (lf 16980091053) (lf 9298023787849274884120) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 698136016963354636) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 95118293049477) (lf 3391773) (lf 1107962482066194444) (lf 95118293049477)) (node (lf 103915728511117) (lf 112161125810252) (lf 9076897063737167347768) (lf 103915728511117)) (node (lf 44535120453701) (lf 94563234840616) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 1130534358286712852) (lf 1990887) (lf 1990887))) (node (node (lf 30238247673875) (lf 3342661) (lf 7969669061156398088212) (lf 30238247673875)) (node (lf 3691421747) (lf 117658348077086) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226540220488) (lf 8855301942174068244526) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 110016824881924623630434348) (lf 936839992360697894) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 119309428007063) (lf 3539321) (lf 747687700647411744) (lf 119309428007063)) (node (lf 31339772813337) (lf 12885491776) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748167) (lf 123151745400904) (lf 119311441748167) (lf 119311441748167)) (node (lf 1990771) (lf 1130538759688732742) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10134560903) (lf 14167666970339222224960) (lf 7231952413996934955016) (lf 10134560903)) (node (lf 1368103) (lf 94562832375852) (lf 8781587017975575740452) (lf 1368103)) (node (lf 12819226783) (lf 711654505716105244) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 1062934733606715404) (lf 16980353237) (lf 16980353237))) (node (node (lf 9961593097067773902854) (lf 3227941) (lf 8707754992490189996044) (lf 9961593097067773902854)) (node (lf 61026049777679) (lf 1135024762163740739) (lf 8707836089169320017990) (lf 61026049777679)) (node (lf 1679437) (lf 105561572507688) (lf 1679437) (lf 1679437)) (node (lf 1876133) (lf 972862741730230294) (lf 1876133) (lf 1876133))) (node (node (lf 100615985504407) (lf 3408207) (lf 6789194534027151147028) (lf 100615985504407)) (node (lf 93091568025198314593337380) (lf 16912449576) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 7822284277342989189172) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368015970476) (lf 1130512369932877872) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1269907) (lf 116561319460899) (lf 936845484885409824) (lf 1269907)) (node (lf 94298575369917379513745432) (lf 1032264) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1777753) (lf 1135019264605536332) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 1108015258960576620) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1138821) (lf 135805928128694) (lf 6493893499862860808200) (lf 1138821)) (node (lf 86441664369572614550798358) (lf 15033172003) (lf 1098987168514752544) (lf 86441664369572614550798358)) (node (lf 2056381) (lf 138552827412566) (lf 2056381) (lf 2056381)) (node (lf 123709622509721) (lf 1130481580922486792) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 83572078723204) (lf 3293449) (lf 8781713103371979554824) (lf 83572078723204)) (node (lf 26940786647049) (lf 100060390514742) (lf 7305739412282139934768) (lf 26940786647049)) (node (lf 1630403) (lf 819741997224230942) (lf 1630403) (lf 1630403)) (node (lf 53332287299617) (lf 882783600545136654) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 29139004497941) (lf 3309873) (lf 6493992582353198022670) (lf 29139004497941)) (node (lf 8781505959783715651726) (lf 138548666662936) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 7527082324569524437036) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911015) (lf 138004547862560) (lf 16040911015) (lf 16040911015))) (node (node (lf 13745439023113) (lf 3440987) (lf 882787994900365334) (lf 13745439023113)) (node (lf 31339772796967) (lf 11677581358) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319301) (lf 963870381587365942) (lf 134704470319301) (lf 134704470319301)) (node (lf 131957436268774) (lf 1130534360702631992) (lf 131957436268774) (lf 131957436268774)))) (node (node (node (lf 2483134469) (lf 2072827) (lf 8707538817509052563464) (lf 2483134469)) (node (lf 35736342732825) (lf 810733699330375708) (lf 9076545771971115532324) (lf 35736342732825)) (node (lf 8389107765) (lf 819738698689347608) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 1130512367248523272) (lf 1810635) (lf 1810635))) (node (node (lf 7453250302387237781643) (lf 3227925) (lf 9076464693983683182604) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 138546787188803) (lf 9076861030542101807152) (lf 59926403915789)) (node (lf 8412670172895966150788) (lf 864777998329970718) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827427) (lf 738675560972320788) (lf 827427) (lf 827427))) (node (node (lf 99516339626117) (lf 3440955) (lf 7969876223440722624526) (lf 99516339626117)) (node (lf 11216124835161333678120) (lf 138548935098396) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 100948774286038799349235726) (lf 7896125292435443646508) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 1130517866685792292) (lf 16040943787) (lf 16040943787))) (node (node (lf 48930482233353) (lf 3244399) (lf 7969786155846221561878) (lf 48930482233353)) (node (lf 135802102669479) (lf 138550545711156) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 9298167925027583557696) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7583965233) (lf 936857579513495579) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1105927) (lf 1040497) (lf 9002749773083725561864) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 918821190502998046) (lf 7305793448880598712356) (lf 88253503491431971867082756)) (node (lf 4362592287) (lf 1134990677303164952) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 747682759690207244) (lf 6510321693) (lf 6510321693))) (node (node (lf 918820095354028164) (lf 3522845) (lf 7305649320498383061004) (lf 918820095354028164)) (node (lf 8707709976289488486564) (lf 117653516173347) (lf 8707800059272789360708) (lf 8707709976289488486564)) (node (lf 44535120453641) (lf 95665967710248) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925283) (lf 747682760361295894) (lf 1925283) (lf 1925283))) (node (node (lf 47832447000599) (lf 3260743) (lf 891794094777696276) (lf 47832447000599)) (node (lf 12148170899) (lf 10604232734) (lf 12148170899) (lf 12148170899)) (node (lf 131956429430988) (lf 1008901980485648430) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127639757) (lf 1062940781927301158) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 119309428007049) (lf 3441021) (lf 891802890870751264) (lf 119309428007049)) (node (lf 4362543159) (lf 117660629778496) (lf 4362543159) (lf 4362543159)) (node (lf 122610110881943) (lf 1135023662652096584) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577896691) (lf 1130533262801600592) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 8707691939896383438856) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 107213927071788) (lf 8781623046772594769956) (lf 88859811120682653817520134)) (node (lf 4362543137) (lf 85767141785628) (lf 4362543137) (lf 4362543137)) (node (lf 16980353181) (lf 1098955283147685900) (lf 16980353181) (lf 16980353181))) (node (node (lf 96217938911367) (lf 3162407) (lf 9076861010750892507148) (lf 96217938911367)) (node (lf 97318524510375) (lf 138551552360572) (lf 8707836094666878156880) (lf 97318524510375)) (node (lf 44535388872717) (lf 117653516124200) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547845) (lf 1107970730551590934) (lf 16443547845) (lf 16443547845))) (node (node (lf 118209782161559) (lf 3211601) (lf 7969822183543728963604) (lf 118209782161559)) (node (lf 101716973740181) (lf 100067101294636) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 98961281581108) (lf 1744981) (lf 1744981)) (node (lf 69826572574823) (lf 1130522265537675312) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 51129505521685) (lf 11544059948) (lf 1107982273275625504) (lf 51129505521685)) (node (lf 106115288703129) (lf 123158993305676) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603545) (lf 1080987063388209230) (lf 48934106603545) (lf 48934106603545)) (node (lf 1135041812513849524) (lf 1130538762373087342) (lf 1135041812513849524) (lf 1135041812513849524))))) (node (node (node (node (lf 1138823) (lf 974965) (lf 9002650693891923230728) (lf 1138823)) (node (lf 122606218043535) (lf 16912449603) (lf 1107999865461932064) (lf 122606218043535)) (node (lf 2056383) (lf 15033417824) (lf 2056383) (lf 2056383)) (node (lf 119311374647448) (lf 85221278220296) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 10201669764) (lf 3195149) (lf 6051171644292049518604) (lf 10201669764)) (node (lf 3020251147) (lf 918841539252813888) (lf 7305793455477668479024) (lf 3020251147)) (node (lf 46734412161093) (lf 1134993975837786142) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179345) (lf 936833944174329870) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 46732801187861) (lf 3424565) (lf 7674584203072756809742) (lf 46732801187861)) (node (lf 26941189365801) (lf 94568469331996) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854109071898132676) (lf 864785691287486508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16108011748) (lf 135250333057056) (lf 16108011748) (lf 16108011748))) (node (node (lf 31338296188951) (lf 3318163) (lf 1062931982679539734) (lf 31338296188951)) (node (lf 65424767508503) (lf 131953073193006) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771141) (lf 963870381587415094) (lf 134704738771141) (lf 134704738771141)) (node (lf 131957436235950) (lf 936856485035114564) (lf 131957436235950) (lf 131957436235950)))) (node (node (node (lf 4630814725) (lf 8389566573) (lf 792708304429383688) (lf 4630814725)) (node (lf 10625612834976808796184) (lf 918841536836894748) (lf 7674638258362913259556) (lf 10625612834976808796184)) (node (lf 12953559221) (lf 7527046284777389129752) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 1130522262853320712) (lf 1827019) (lf 1827019))) (node (node (lf 42334217674763) (lf 3211543) (lf 792710503452639244) (lf 42334217674763)) (node (lf 90673421238059478307602444) (lf 112155421147203) (lf 8707746009480191049784) (lf 90673421238059478307602444)) (node (lf 98531217785703672605851654) (lf 1008893184392675358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942187) (lf 882790749048438804) (lf 942187) (lf 942187))) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 8781623034677966864398) (lf 6641530511650192507012)) (node (lf 132504104607919) (lf 95668115193886) (lf 132504104607919) (lf 132504104607919)) (node (lf 44535523156041) (lf 954857687458938924) (lf 44535523156041) (lf 44535523156041)) (node (lf 59930564993069) (lf 792724804284579878) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 84628054252196339615170568) (lf 3482023) (lf 8707745990788493377558) (lf 84628054252196339615170568)) (node (lf 7010591510958326464662) (lf 112162400469046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 1135012667670364224) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194321) (lf 1130522267014070342) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 4764803079) (lf 1024113) (lf 9076545756577952743432) (lf 4764803079)) (node (lf 99517413499013) (lf 1080950779504255006) (lf 7674737337554715590692) (lf 99517413499013)) (node (lf 4228243487) (lf 963853888912998424) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 1130511268005314572) (lf 8389369933) (lf 8389369933))) (node (node (lf 918828892453707908) (lf 3473695) (lf 6494001588452941152268) (lf 918828892453707908)) (node (lf 8707709976289488437388) (lf 138551552344142) (lf 9002983993249698086980) (lf 8707709976289488437388)) (node (lf 48933166948361) (lf 918833285130780712) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693637) (lf 828747553654112278) (lf 7315693637) (lf 7315693637))) (node (node (lf 47832447049751) (lf 3457353) (lf 1107966880112705556) (lf 47832447049751)) (node (lf 1482805) (lf 12885426216) (lf 1482805) (lf 1482805)) (node (lf 16107962577) (lf 954858784151945262) (lf 16107962577) (lf 16107962577)) (node (lf 139104396091597) (lf 1130537658029604902) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 972878684850651272) (lf 3359103) (lf 1098968476816801824) (lf 972878684850651272)) (node (lf 4362543157) (lf 12885934144) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 117656200593480) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 1130537660848177232) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 9076680864566774104072) (lf 13356032135)) (node (lf 819750800901554310) (lf 107213927465004) (lf 7969786164642314584102) (lf 819750800901554310)) (node (lf 106115557171377) (lf 7527046286976412385308) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338079) (lf 698140415144149006) (lf 6510338079) (lf 6510338079))) (node (node (lf 95668115988618) (lf 3309863) (lf 9002686725987477143566) (lf 95668115988618)) (node (lf 97318524477583) (lf 94568200896536) (lf 9076897076931306881104) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 8456306728) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986864231) (lf 137999849668640) (lf 7986864231) (lf 7986864231))) (node (node (lf 100615985488007) (lf 3424597) (lf 9076680871163843870740) (lf 100615985488007)) (node (lf 103916265447573) (lf 11543363628) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610181) (lf 1135006070465953844) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826438324303) (lf 1130534360165761072) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 85837127663781805736280084) (lf 11677491246) (lf 1071957873766367264) (lf 85837127663781805736280084)) (node (lf 105565532897432) (lf 14227767374) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973401673) (lf 9298167936022699835476) (lf 5973401673) (lf 5973401673)) (node (lf 7986896983) (lf 5534653800828964536328) (lf 7986896983) (lf 7986896983)))))) (node (node (node (node (node (lf 286725) (lf 65428660084791) (lf 8707493781512778776584) (lf 286725)) (node (lf 846763051944411276) (lf 13690830915) (lf 972885277557686304) (lf 846763051944411276)) (node (lf 516147) (lf 1032270) (lf 516147) (lf 516147)) (node (lf 48933972287513) (lf 1135030259856408672) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 9740061028098481635332) (lf 3514795) (lf 8707800026287440527368) (lf 9740061028098481635332)) (node (lf 26940786663461) (lf 107214061289518) (lf 7969885243834116915238) (lf 26940786663461)) (node (lf 106115624272048) (lf 918820090991411228) (lf 106115624272048) (lf 106115624272048)) (node (lf 6375989279) (lf 747682759824424974) (lf 6375989279) (lf 6375989279))) (node (node (lf 10134659219) (lf 3359023) (lf 882783596853854222) (lf 10134659219)) (node (lf 96218744414351) (lf 10201137176) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 123153758814248) (lf 114912724082885) (lf 114912724082885)) (node (lf 6912794663) (lf 107762541953056) (lf 6912794663) (lf 6912794663))) (node (node (lf 7895918115861830975622) (lf 3424599) (lf 9076770943156391444500) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 138550008840236) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 9298239976024551850036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438094895) (lf 882806692436803640) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 7158066364012550996100) (lf 958521) (lf 7969660047360073564168) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 918841536568459288) (lf 1108016358136594464) (lf 8191210140077751713934)) (node (lf 2056363) (lf 702645109988229144) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 792718755695558664) (lf 761931) (lf 761931))) (node (node (lf 80396297311661228071944203) (lf 3211535) (lf 9076437672385918910476) (lf 80396297311661228071944203)) (node (lf 8633859947400709554314) (lf 107215269642304) (lf 8707755012281399296048) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 810734799580200990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958095056) (lf 1130533258372415502) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 86321931657363) (lf 3424567) (lf 6494001589552452780046) (lf 86321931657363)) (node (lf 62126769446959) (lf 10469572636) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898083468) (lf 94563235069996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1966308) (lf 792723704772952100) (lf 1966308) (lf 1966308))) (node (node (lf 18143619751945) (lf 3195235) (lf 7231862349700968775702) (lf 18143619751945)) (node (lf 93696104703966975552176150) (lf 12080185396) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705007206549) (lf 1135012667535720512) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946225) (lf 1130533261996294212) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 10000375941) (lf 1139548160517701820) (lf 972852292208558088) (lf 10000375941)) (node (lf 319523) (lf 1080949679992627228) (lf 9076590807967389319204) (lf 319523)) (node (lf 12685058205) (lf 810731501045317656) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 1130537656016338952) (lf 1728667) (lf 1728667))) (node (node (lf 9887797121271134789636) (lf 3424537) (lf 1062926485121400844) (lf 9887797121271134789636)) (node (lf 103915728511141) (lf 1080976073842098252) (lf 9076734934150581715000) (lf 103915728511141)) (node (lf 126457193447558) (lf 864785690750451752) (lf 126457193447558) (lf 126457193447558)) (node (lf 1876163) (lf 1062934734143586324) (lf 1876163) (lf 1876163))) (node (node (lf 7822230220957885309060) (lf 3227973) (lf 6051207677487115059220) (lf 7822230220957885309060)) (node (lf 131954281685166) (lf 112160789856286) (lf 131954281685166) (lf 131954281685166)) (node (lf 62128917192783) (lf 7896026214343152943150) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824881924623630630988) (lf 1130511269750145062) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 119307280507029) (lf 3375481) (lf 9076861016248450646038) (lf 119307280507029)) (node (lf 9076653868811560468630) (lf 131953610063926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511405016791359471638) (lf 1135019264605519944) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507057660081) (lf 1098987171132375110) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 4764917767) (lf 925793) (lf 8707655911099364409352) (lf 4764917767)) (node (lf 1026915284114751620) (lf 112163272884264) (lf 9076689887159191650340) (lf 1026915284114751620)) (node (lf 12953575583) (lf 954846692342661144) (lf 12953575583) (lf 12953575583)) (node (lf 16980386013) (lf 972854491231772684) (lf 16980386013) (lf 16980386013))) (node (node (lf 25840603750407) (lf 3326241) (lf 7969876222341210996748) (lf 25840603750407)) (node (lf 61026049810447) (lf 1135023662652096579) (lf 8707800060372300988486) (lf 61026049810447)) (node (lf 5302231115) (lf 100060793061416) (lf 5302231115) (lf 5302231115)) (node (lf 1941733) (lf 1130512368188047382) (lf 1941733) (lf 1941733))) (node (node (lf 87421443301523) (lf 3457357) (lf 7969732111551181389844) (lf 87421443301523)) (node (lf 64325255864341) (lf 14362001448) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704933395) (lf 8855446057362144362542) (lf 5704933395) (lf 5704933395)) (node (lf 9298240007368016167116) (lf 882802294390292528) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 221195) (lf 3506559) (lf 828759092217905184) (lf 221195)) (node (lf 4362543145) (lf 15033172040) (lf 4362543145) (lf 4362543145)) (node (lf 9076770979996205891734) (lf 131949851967560) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566517) (lf 1099008061853302892) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 155659) (lf 135805189939383) (lf 639585916024897544) (lf 155659)) (node (lf 8117414155484147122316) (lf 14227767363) (lf 972886377069330464) (lf 8117414155484147122316)) (node (lf 1548467) (lf 14228111444) (lf 1548467) (lf 1548467)) (node (lf 103971162662587912732344344) (lf 698134917183275016) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 9740205152083657170950) (lf 3211529) (lf 8707836055084459556872) (lf 9740205152083657170950)) (node (lf 26940786663433) (lf 98960878886964) (lf 9076770953051996094502) (lf 26940786663433)) (node (lf 614467) (lf 7822338307344378200092) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 828747553117241358) (lf 14967038111) (lf 14967038111))) (node (node (lf 1220629) (lf 3178801) (lf 1062927584633028622) (lf 1220629)) (node (lf 7010555477762724118670) (lf 117657945423896) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871693) (lf 7527055302971760164908) (lf 130305886871693) (lf 130305886871693)) (node (lf 1892519) (lf 114359611818016) (lf 1892519) (lf 1892519))) (node (node (lf 7896026205551422750854) (lf 3178841) (lf 738672804677025814) (lf 7896026205551422750854)) (node (lf 9002857884217955877012) (lf 105564793733166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 864791189248278582) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 110621361578709332299202606) (lf 1130517868027969592) (lf 110621361578709332299202606) (lf 110621361578709332299202606)))) (node (node (node (lf 2483101701) (lf 1024123) (lf 6789077433839769534472) (lf 2483101701)) (node (lf 35736342749209) (lf 711654507528044572) (lf 7969741127546529169444) (lf 35736342749209)) (node (lf 4362575917) (lf 711652309242986520) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608356753915930) (lf 882790748243132424) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476787339) (lf 3522835) (lf 7969660049559096819724) (lf 11476787339)) (node (lf 26941055082509) (lf 13086867528) (lf 8707836077074692112432) (lf 26941055082509)) (node (lf 954875284410613892) (lf 9297978755151535980574) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 876645) (lf 1130538755930636302) (lf 876645) (lf 876645))) (node (node (lf 99516339658901) (lf 3277113) (lf 8781478919489890746382) (lf 99516339658901)) (node (lf 91882494649641645491191848) (lf 117658213859356) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 61028197556239) (lf 94566456295468) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726091) (lf 891802896575283236) (lf 15906726091) (lf 15906726091))) (node (node (lf 48929945329673) (lf 3244397) (lf 9002749780780306956310) (lf 48929945329673)) (node (lf 105015777091751) (lf 117659824472116) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 9298113881832055013440) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584194641) (lf 1130537660042870852) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 13221666949) (lf 1040509) (lf 6493992579054663139336) (lf 13221666949)) (node (lf 1466531) (lf 810734798842003486) (lf 7969822192339821985828) (lf 1466531)) (node (lf 16980091037) (lf 864774699795087384) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 698139315498287116) (lf 1810525) (lf 1810525))) (node (node (lf 112710479093893) (lf 3440925) (lf 6125057699778824273932) (lf 112710479093893)) (node (lf 130304007577741) (lf 112158642372675) (lf 8707755023276515573828) (lf 130304007577741)) (node (lf 48933166964805) (lf 819750793317302312) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 85222217744406) (lf 1892547) (lf 1892547))) (node (node (lf 30238650343447) (lf 3162439) (lf 8707538824106122330132) (lf 30238650343447)) (node (lf 7717969971) (lf 123155906297886) (lf 7717969971) (lf 7717969971)) (node (lf 12396716473473078771784) (lf 864786794422992942) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 110016824881924623227781164) (lf 1130517866820010022) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 101715094446217) (lf 3187075) (lf 792723697592205344) (lf 101715094446217)) (node (lf 3825655861) (lf 112163071557696) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415315) (lf 138546787237960) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986913395) (lf 972891879123910736) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11208302727) (lf 3162371) (lf 7305739390291907379208) (lf 11208302727)) (node (lf 30239724216359) (lf 918828892922937388) (lf 9002947946860493013028) (lf 30239724216359)) (node (lf 1581121) (lf 7822131141761518780444) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 1071941932861472780) (lf 14832803997) (lf 14832803997))) (node (node (lf 9961593105863866925062) (lf 3260709) (lf 8707836057283482812428) (lf 9961593105863866925062)) (node (lf 91276186993368266130636814) (lf 1135039055815114819) (lf 9076770970644182138950) (lf 91276186993368266130636814)) (node (lf 44535388921925) (lf 112155286896680) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443613413) (lf 1062934734277804054) (lf 16443613413) (lf 16443613413))) (node (node (lf 118208171548823) (lf 3457359) (lf 8707655917696434176020) (lf 118208171548823)) (node (lf 93091568025198314593337364) (lf 1032232) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 9298023803242437673012) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 936845489918836784) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269899) (lf 10201096216) (lf 972874282441244704) (lf 1269899)) (node (lf 106115288719541) (lf 13690847308) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348821) (lf 112158642389068) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664330421) (lf 1130538762238869612) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 1204357) (lf 1112522164304265398) (lf 7305550239107557474312) (lf 1204357)) (node (lf 86441664369572614550798350) (lf 15033172035) (lf 1107994367903711264) (lf 86441664369572614550798350)) (node (lf 1564851) (lf 14362329174) (lf 1564851) (lf 1564851)) (node (lf 123709622493337) (lf 698139315229851656) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 9195012228) (lf 3326217) (lf 9003074032256896827400) (lf 9195012228)) (node (lf 31338833158153) (lf 963870381587324982) (lf 7674674293757002055728) (lf 31338833158153)) (node (lf 1663171) (lf 86866250760222) (lf 1663171) (lf 1663171)) (node (lf 6510288929) (lf 1130511268139532302) (lf 6510288929) (lf 6510288929))) (node (node (lf 46731190542357) (lf 3162419) (lf 6789140487533087719438) (lf 46731190542357)) (node (lf 8781505959783715618958) (lf 10201579544) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301325) (lf 7822230229749414133804) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577781959) (lf 130852286480416) (lf 16577781959) (lf 16577781959))) (node (node (lf 31337759301653) (lf 3473755) (lf 891795194289324054) (lf 31337759301653)) (node (lf 34638441930791) (lf 116559910174766) (lf 34638441930791) (lf 34638441930791)) (node (lf 117112149942421) (lf 1008906378532159542) (lf 117112149942421) (lf 117112149942421)) (node (lf 1080995317913796782) (lf 891820483057057819) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 4630618117) (lf 2056435) (lf 9076473698983914684424) (lf 4630618117)) (node (lf 53328528777241) (lf 819740898585133084) (lf 6789194542823244169252) (lf 53328528777241)) (node (lf 4094009373) (lf 864774695634141208) (lf 4094009373) (lf 4094009373)) (node (lf 2056413) (lf 936833943771676680) (lf 2056413) (lf 2056413))) (node (node (lf 1155085) (lf 3277077) (lf 6051207673089068548108) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 8456306755) (lf 9076897059339120836656) (lf 90671650296583557193433100)) (node (lf 1630279) (lf 1134993975838048286) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 747682760227078164) (lf 876647) (lf 876647))) (node (node (lf 117108525670533) (lf 3473723) (lf 8707745986390446866446) (lf 117108525670533)) (node (lf 11216124835161333661736) (lf 10470015004) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 100949364644900102929465358) (lf 9298077842039919706156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 1062939682415673380) (lf 15772246187) (lf 15772246187))) (node (node (lf 48932092911641) (lf 3285391) (lf 7969822184643240591382) (lf 48932092911641)) (node (lf 135802102669463) (lf 12080627764) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 1008911878103760960) (lf 1761367) (lf 1761367)) (node (lf 16175194349) (lf 936857584546742342) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 1006706695) (lf 1040481) (lf 9076536749378697986056) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 918841536971112478) (lf 7674728330355460833316) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 83571340017688) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 792718755963994124) (lf 6241820749) (lf 6241820749))) (node (node (lf 918828891447050372) (lf 3359007) (lf 7674584201973245181964) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 117653516173379) (lf 9002947964452679057476) (lf 8707655931444491223180)) (node (lf 48933166964745) (lf 819754091852234792) (lf 48933166964745) (lf 48933166964745)) (node (lf 8929278100447367282850) (lf 1130494776001740822) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 30238650327059) (lf 3293511) (lf 972858889278324756) (lf 30238650327059)) (node (lf 16308936883) (lf 11543085096) (lf 16308936883) (lf 16308936883)) (node (lf 15034097868) (lf 1080959575597318190) (lf 15034097868) (lf 15034097868)) (node (lf 139104396091621) (lf 1130533259983028262) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 972861642219094152) (lf 3473789) (lf 936838887815544864) (lf 972861642219094152)) (node (lf 31339772715033) (lf 123158187999296) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804250415303) (lf 116556688949320) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 1071971070926241872) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13355835527) (lf 3227907) (lf 9076626821371245559816) (lf 13355835527)) (node (lf 88859811120685952352403462) (lf 963864884029186092) (lf 9002983975657512042532) (lf 88859811120685952352403462)) (node (lf 4362477601) (lf 1008892084880736284) (lf 4362477601) (lf 4362477601)) (node (lf 1826911) (lf 1107970729880502284) (lf 1826911) (lf 1826911))) (node (node (lf 783713206178758790) (lf 3211559) (lf 6051198666989325418510) (lf 783713206178758790)) (node (lf 97318524510351) (lf 85772107743256) (lf 9002983999846767853648) (lf 97318524510351)) (node (lf 59928820162573) (lf 123151745351720) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443547813) (lf 1107967979960582166) (lf 16443547813) (lf 16443547813))) (node (node (lf 100615985488019) (lf 3244369) (lf 8707691946493453205524) (lf 100615985488019)) (node (lf 99517816152213) (lf 105564659515436) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369477) (lf 954862082686779444) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826572574799) (lf 1062946279485440048) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 51129505521677) (lf 11543273516) (lf 891813885987192864) (lf 51129505521677)) (node (lf 864792845495992472) (lf 131955086458956) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287348809) (lf 123153758814286) (lf 53332287348809) (lf 53332287348809)) (node (lf 1103514964915290292) (lf 1108019656671526939) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1204359) (lf 7986913369) (lf 5534689829625983565832) (lf 1204359)) (node (lf 855771350710796430) (lf 1032259) (lf 1062968266563715104) (lf 855771350710796430)) (node (lf 1466539) (lf 138554572243056) (lf 1466539) (lf 1466539)) (node (lf 123159866687640) (lf 137997836353544) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 1138699) (lf 3244301) (lf 6493893502061884063756) (lf 1138699)) (node (lf 11745468587) (lf 963875879145463872) (lf 7969876242132420296752) (lf 11745468587)) (node (lf 55531042086981) (lf 86869874638878) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961617) (lf 1130517865209397262) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 83417800140907063963435012) (lf 3473717) (lf 7969732108252646506510) (lf 83417800140907063963435012)) (node (lf 35737416622125) (lf 95667980976156) (lf 35737416622125) (lf 35737416622125)) (node (lf 8117504253868195217548) (lf 7527136367765052981292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16108011748) (lf 135248185573408) (lf 16108011748) (lf 16108011748))) (node (node (lf 48930482233367) (lf 3375457) (lf 1107967979624333334) (lf 48930482233367)) (node (lf 65424633159703) (lf 138550143057966) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307415701) (lf 8265105215404137693238) (lf 119311307415701) (lf 119311307415701)) (node (lf 131407344877742) (lf 1130517868833275972) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 9463472261) (lf 114852565098911132447113276) (lf 828737101985218568) (lf 9463472261)) (node (lf 10625756950164884652056) (lf 85767142006812) (lf 7969786163542802956324) (lf 10625756950164884652056)) (node (lf 12953559213) (lf 7895981166252251250712) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 1062934733338279944) (lf 2056415) (lf 2056415))) (node (node (lf 42334217805837) (lf 3277079) (lf 828739301008474124) (lf 42334217805837)) (node (lf 97318390292645) (lf 112163272900684) (lf 7674737348549831868472) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 1134993975838097438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 891797948303196180) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7822122132367603810436) (lf 3408193) (lf 9076861011850404134926) (lf 7822122132367603810436)) (node (lf 132504104607917) (lf 98966650126366) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750412365) (lf 9298239971626505338924) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 1130500274633703462) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84628054252200188107210760) (lf 3506547) (lf 9076689879462610255894) (lf 84628054252200188107210760)) (node (lf 9076653869361651925158) (lf 12214452278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 112155421147208) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194289) (lf 1062958374113345606) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1543626759) (lf 1024097) (lf 6789194527430081380360) (lf 1543626759)) (node (lf 125906229502117) (lf 1134993975838007326) (lf 7969885242734605287460) (lf 125906229502117)) (node (lf 8523341871) (lf 1080947480969461784) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 891797947766325260) (lf 6241755165) (lf 6241755165))) (node (node (lf 1171471) (lf 3490079) (lf 6789149493632830849036) (lf 1171471)) (node (lf 1433647) (lf 8456355907) (lf 9076770969544670511172) (lf 1433647)) (node (lf 48933703852041) (lf 954862082686615592) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693605) (lf 1130504671606538262) (lf 7315693605) (lf 7315693605))) (node (node (lf 84022336846697872777953286) (lf 3244363) (lf 6493992585651732906004) (lf 84022336846697872777953286)) (node (lf 31339638579237) (lf 589864) (lf 31339638579237) (lf 31339638579237)) (node (lf 131956429430988) (lf 963865983540903982) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104396091565) (lf 1107976778201088038) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269787) (lf 3383707) (lf 1107975676205760544) (lf 1269787)) (node (lf 31339638497305) (lf 13690830920) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116066455) (lf 1080987063388209224) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566579) (lf 1130538760359821392) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 7305658333200028598407) (lf 3326211) (lf 8707754990291166740488) (lf 7305658333200028598407)) (node (lf 1035927981531652258) (lf 918829992434565166) (lf 9002803832771928522790) (lf 1035927981531652258)) (node (lf 869299194305118384) (lf 7895981168451274506268) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6376054863) (lf 1130485979371716622) (lf 6376054863) (lf 6376054863))) (node (node (lf 95668115988614) (lf 3326247) (lf 9076473702282449567758) (lf 95668115988614)) (node (lf 131403519221927) (lf 95667712540696) (lf 9076861052532334362712) (lf 131403519221927)) (node (lf 100344827885064449117683724) (lf 112155421147176) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927751) (lf 96767425511456) (lf 7449927751) (lf 7449927751))) (node (node (lf 118208171532423) (lf 3473749) (lf 8707754996888236507156) (lf 118208171532423)) (node (lf 134702859493557) (lf 116559775957036) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972254741) (lf 98964502806580) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438324271) (lf 1098975076504469552) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 85837127663781805736280076) (lf 13087653934) (lf 1098979471933243424) (lf 85837127663781805736280076)) (node (lf 105565532881048) (lf 14362001486) (lf 105565532881048) (lf 105565532881048)) (node (lf 48934106505241) (lf 1135023662786642004) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986896951) (lf 630578716770140168) (lf 7986896951) (lf 7986896951)))))))
set_option maxRecDepth 524288 in
private def p36644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6241db9270a8db023ca35c1b523ad51a617182728bd3122c370857d094d179e2f3863b0bd1519e03e937aa8cb15a42f254638dea16749eb49a589262692a30c19b23ad517e017802b21ad517624684bf02c250fc4aa545b8e0616fc25f5459811a4f2e4ce8894878b072c9e543c38786105c1e25457807e506aa2ac05f04260582a29c6e90e45514612382e104e603aca27c8f9289b270c454544b802e004c0c254498026061aa23c247052209cca22d3f10119130e24a84c2a887058ca20c8fb287f26dc45f439180ee131a1c6c391081e0e32a1ec66328771a2c351536180fa4d82a1cc1310cde16ba2ebc5d7098550de375871ca86b00fc049801d01ad47e60c69153035e47e20c6c1ad0372455a0c4c18d003e0622a19c2490092098a3fcc3eb07ce310a3fac10702791dc63fc86c50fe91db63b886c30ed9240e4de89029b5f1f9c3f48daea8630a6c179542f8b2e1932a16c0a901a550ae3ea87f2844b104c206868d04490a16235846d050950a623483bca84f041c0c354258f0e14dc4b189d312d9508e233848284af091401a82b504ad50860838142a83f02a407d541d815203daa0dc0a901ad20663ea87f6902b20543668818a833119c242533983d64ce4326450588ca1412355cc4d109e313a354c6ab0c621aa24f4c9e91277102c4a0893aa82f0e94a0ac9e3124f272c4935413876e178aa08c1e90419503e34686a2a81b02a406a540b83de07a406a5409815203e2a03c24d0542009a9f1c05d27c550161cd8274a807119423f540180421b5a9ffc70727fb123425e53fb891a01a425f53f986a610a29fbc04f027d4fd6123819b073e021c9f9c27527e31e6c446410d821a17442b953ef882619329f6c2e117294fae9f58bb50fca2eb29f5c7e70fd230329f4c08b11d723ac9f3c9d1111d244e4e18912a7cb273c48753dd93924f7404553e3891a12f49f0c08b27bf253c9eec9cf11194f6e00f802501f14f662958be092fb272c4be53d7892601142594c7797b22ccc1158b509393123412388f5129e09d440284be8a8f31d42a38c769107220c4e453d5891612929e9c8e927a3273c4a753cf8c72192c28f53cd848a095a9e5c06d01294f260d3819b036645229e3caf904562c129e2c21316713ac67588e1b0326385a758c1a703363ac29e1c7090e394ef641b93bca783227c47653bf858610a29dec7d70c994eee3f7884481bb041c09f40d981b2005406e532188d64c829dcc1e308b2053c10a421783c611740748216844707ac1114505853e0ce418a44ff89fe189c28253b78b8a4ed69af88daa76721744278e04908f19c44234147906a211442387d50dde1b5a0a0c141002e051a244c24900861bdc1c18268890f12242068486813b0274009809aa76301b404d53af809e12ba43ac01110ea21ca9d6c73309d5132e03d84caa68f0ce49a348c79396231a265c4950bbe1c5c26553ab8dd612b29d4c6ed0e4122e612588b8a71712549c548b987660a0a08fc8f1023e21f643e88b88f831f0407f45a38f921c92264c5d7099116562ca85a30c994e9e125870f05014e961ac8428a74719ac29153a1809e050a9cfc107031524be4db892e898b1254262539d892609240288026a73715a432648b393a222ca4d9c9cf13654e667558ea90c994e5e37c805109614e564ce894aa7271f241a3539193a223aa9c7c7d5102d13162ec84c4a71b1c349c1538b8bb213229c4c109085123ce02683870285220644088f2816b07bc05a42f585f60bd42145387816203e29c2c49509894e0e24a84c6a7031c4c38d8310a6f712549bd537fa6a63a2a9bbc4110629235e9bb88d6a6fb221446e537b8e36131a469c66911a54de6225820aa6ef277c4cf412b826e04ac0135375853e0c52105c66f04154dce24a84caa6e31c6c265535d83d24d729b7c24b0e360a1244fc9c3113d4db62218484a6b707a49ad496b93be25aa9b5c949116f26dc45b49af938626ba490c6650a3d22264448920a6d3199c9b3c44926cb20d4423536393a225129b0c71b0505260e4ef898292df23344d04885910a25ba4c5c9a313154d7e44189869257262c4d1892aa6a307a49a8535d8ce64d6e220820ca6b3252c4ce88f0a6af10fc9a0530b8ce64c2a9aac91d1396233a986c6bf261a250a9a8c67526a14d4e0f581ef01f14d46227820c93ab24744e589d4a69f0a7c188534d8e161c72393c6c110251c9639286c10e4d4d2e36086c30f29276644389d8a6931c444095347887e11fa9a2c0cf04194d0e126824f08514d0614f82d8a67f1044188533d80d6025c00a80f8927f24fc466c9d311994cee07a8224a6730434111491b93a6246a99bc34d06dd4cd62f985630b154cce2b185c4a6630d4c997c29f088a10a2996c1e10cc207f2995c447025e4c22994cbe101d22d12445c88b13061712993c20d0412111c0a15325869a0e92991c13303b94c860f5816d04454c7e374871c934b1bd4259479d91d21e6e4e788f481ff1e6c365879c81fb03f400e80fe921b2224486487190e2269435f531d85e62794484c9bd1211241e4ef8906a637041c013531983d6089298bc5690b5d4c564ef88d6a627279c46fc9a311bd27764ef89dca62310f423f530f888a0b52986c9cf13494c2e0f480d111a7112c1064887910e234a105c1e90262082a984c1e904154c1e39c84250c99) (ReplayFast.packedGroup 6 0x274449e89a712b253929cfd26b29c248b4147923d295649a4a3594e1245a0a3c91e94c729c248b438394e3048e0174246948d011200b48b2939f097e25444e889a7290a204aa46c48d111e225c4e8893d134e2564a42948d097d538ea358393000a46ac1db94c6800b017424685bb097e253c4aa89cf136e223445f8004a95749aca55819129c60fec8eb819b034e46ac8b28385020e49bc0c585db29cd538e93594ab29c61c8c37494e9a4de539e40e9270a9cb1afc3fe84bea9c70edca3091aaa9575274a70922d0e0e091c02e848d0112223c44b8895111a22444e8893d133a273c4e189a7128a21cc4ac88fd1176238c9ff84bf0b6e52aca42881724e2516c8d581cd07fa062430f846f04221a4412091d6a90b1b143e6871f0d7e1efca4254ab848e0e4c13b82df295646ac1db927129c61c7c36186e90f3249bc93687cf0e561afaa71d2710f7e49b439587fd0d7d52ae2db94ab020645940e994b10c39538602e848d04961c3c45c828323560e4c1da927128b616fc4a78955139e26dc44688bf29c249a40d18005811200140b154e180ba5274a308088a9bf009406d54dda4ba01742468291053248b491e824b0e1e0a04a4094bf05fa0b7c936911d0dfe12f44a78953139e270c44688a901de000ca4c80888f034e343c054db8dce1c7aa02c24700b602463829404811f1cb43b54001811e000404854d985c61e2aa6bd24d29ab0ed414154d3891600c425354cb8f6e1f14a65926ca99f1cb43cc539f8b6e16ec8d581c5273d201e3db87090f311e063c08806a97706e40478897127a2564141948324e2123437383bb235616ec25f86ff24da527e3db93c293931f14239923c9263124ca5d4781a4ba1b9c498924d293e48b43c08029006200b4a2f949d24ae459493484930a3612d42d494928f031c1c123805d299e09cc16f848d01164f8c4478897111a274449e89cf134e25644e492710e16523c36987cd0d7e1e0493694d18f6e1e62a67c05d091a23fc47a893d139e256444684bf011e022c30094afa93a49a2a4fc05d091a092c38788b923560a0c1da927128b620844a79269139e2234a4f493180ba20ac934949d0116225c44a888d127a26744e7895911fa24c49168707139249c438594b5291d24c602e882b24d252740458895133a24c444b893d12b2223c4e8894504961c3ca578393050552be373870f0e3e1c3ca4e805d091a1edc3e2926d247a1bfc4118827097e49c493785b7295e1f540d094cd902e0eec8d54807a71a201aa65c2e3247953062458031094e17a42bf94c124de0e148b254c98f7e1c92a63c82124e1531646688d8a7cf4f9c4a254c3806217a2a60c031094e17a42ba926f0dd22062a5ec82b24d1529610991d6a92f1f343e7926f0dd21fda403d26b24ba123402e9497293a022c44b8895127a26744ac88fd100e0e4ca43922d294a49341da83b324e2516c8d554a580ba52740458895133a23f44038393290e48b44988897127a256444789d1128a1234a5291ab28b6068493894c10dfe49b4a4094bca9830174a4e808b112e24f44ac848d294a46aca2d81a1112a267447e88070726521c9168931111e27444a293e324e21c3c1258393091a0a04a5e94bfa9020bf49368531223952f6a57923ca977013c25954af904e11cc93783ed0dd21f541ae87f70aea1674a5754a580ba52740458895133a23f44038393290e48b4a5294b7904649c2a54c7a10e3d521e123870704e9201e02e949d0116225c49e8959091a201c8d5945b24e252a49168707097e16dc40a4807911a273ca5b924d039a521c403922d29731c3c45c5487912a267447e94a50bb648b40c582470e0e521c0128273247a0b7c17080fb223952dea5b92710e062724a54922ca96f1c2c2ed8817296b1f54a59c82724dd52c62ba859f295f129c92b54ad88e2475aa55c15f0022084404f80e302024472a54c70f294f092c14154a58e1e092c1dd8282a9471ec4a50c473066952760148031005a5272403d2710e0e091c246888f112e22544e8893d133a269c4ac88fd097e09d4139880705be1afc394872b24da1c243cf549f811e022c0ca8029006252768b292570b3e526e24986eb09654fce12381a107324fcc04754998366475aa4bd25d00ba49a4415924d292e48b4125870f11720a0c8d583b5034649c404793df2905525e934925d292e51b2a43c70b0e0e091c246888f112e2254a4389d1127a26743df89a712b223f4936948f0e561f3435f54978e160174a35808f112e225449e899d12b223f4a4794958faa524e412926ea9230b84139548f891a091c3838275097e0e4ca46c5b7102d522e16f8100a90f1c1c123848d111e225c44a89d1127a26744d3895911fa12fc13985b705be521aa36d25d24d201749389483129e273c446946ca913255ca398272a90f205c36987cd0f321afca42c72b24d9206e16f8531103649b2a41c48d0e0616e425f548185fe4e9aa3fc1d5013951f600980230dea167425942c1859a0b04214547ba6c62542a3cc93d12b151de009801f28eb16841c28142a8e7267447e5471832207540e7926922ca16ec081945ca8df18f428e47978da61e5a40dc71110365146369879e8bab17542e8864c801314c4936400780f248b403d925d0e0e01cc88e80030002001c00482e128a209cc10888ff127a256425f85b70b72)) (q (ReplayFast.packedGroup 6 0x1cb43db876a87731acca5841618dfe14c49fe40e3911a273c45d8897127a256444789d110e6123425f816109761aec0718010801f1c3ca2983f88013497402a800900f201cc0b98171245a49348288291223a003c93494f124e21c1c12381910002225c44a893d133a256447e93ff103609ca007c7070522091c0c8949d288e023416f82e105da225c44a923d24da24f44ce946d0e121efc4ac88fd24e21e5ca474009a4ba076c02a924d20a246aca8b922d00ea4474387819100425274044888d139e229445d91d704260ee414c923d001201d488e870f00aa0e4c13c815f001e03b42989508877346ac02a90512a2e48b403a911d23ae084c2468191293a022444b893d12b2516c938888d139e229438780211e66546c1dc800984fe0b7c17f800901e10ee603a83b9043e2ce2a8dd1ab223a475c1098f33247a11c459c8b5d08ce087aa8cc291011a4fc4a8a539f8dd61ba492b939f24dd545e148870727e554561cc9486aa2707442da4083a71a020a9b0c24b26c15446a2780eea9fb070c04c45b58082024a2d8c5b10c6616d2a78c06929e10fe68b2924d24de0e341b38c4481371a3435340838106414404d83f8a71f00dc081857f03e6048286bc5b70b7249c4385938e9153018c24685bb042612fca2e8953001e270c45480ea81373ccc04b809b008a010401f81d524ae459486b926923ae15fc0f98be32a162c9a259c49309650fe61fc86d929f9543e9fe950d81de51344a954fda49a1c8c38594b687f349341fc94fd2355542e3378208aa1349b43df871f2a0f1b0c3cc54fd8136072ca5e43f9a49a0fe49168399249a025c5af8bbb00820f841f38ba7179a0d4c21e838899d7475c916924d247a0a342388ce529fa33aaa82c41f061d0fe692e80672a06435c1fc924ca95b1c7c36b82a50f220c521fcd4fb24ae00dc387824b05020b7c24687250e461e84373926b09f212944a58943133a273c48a894f07f248f415994ad0665540e01f8096aa0309cc19a93e5a7ca23d2a7fc471179a2eeca7ec463077a103c23f54fb8e1e5232a7cc9cf117553de35a86ad073209d24e2c493138953d6298878a8d67167c2d086b324ad53ce2ed83b703110fe61fc93a6a9e3520ca398091848e0242a77c2e319a953b6395874aa90b091c3df926d0e020bb4a4282770726204aa75c10302c5539617e93a6a9c71b3c3688026a99b0eb421454bf85be03eaa39d47312ad52ee24a86e7138b012c28d84b08993125438584c887f35204a5f926d0dfe4ff2041c083299a0fe4a5d922d051e48f43c489c4a9c30bdc16180af054d271693886d91e6a49ac36d86dd24de495c39186cd138a5376249859d0fee4eac3f88449108d533636c94cb8e161c8aa5dc6d9295f1c3c391546d80b60e6c13a88f5139e2234000808b037252ba9eec17503b51ace370926e8c331f6421443f9a71a1ab492e805d27ba49741fc946d00ba186436c949d01161acc91694dd247a517e3e2871e8d6749c402e86b3293a022c44b893d12b2516c8d588b91393208c92643f9a4ba017430c86d90d6a1ab44e49269297648b4a65924d299a517c92b84930e3e1e843db87c524da48f417194dd04e60fe447a846f139e243c19a54dd8d6a1ab444a899d11fa09cc16f82e324da535e3db94cea8bf017401886e10116517c93754cd87260edc8d581a30009532e4e494bca977092ca6b824b24d2497402e94ba9393017430c86d90d6a1ab4a4e808b112a267447e8915139248b413994cb0e39272612594d704961b6438f82810f421f144e482df066a48f2a35c47307d9186693586dd24ae124c30c870d098d1866356925d00ba18649eec70f0e1648b4938946d293a4f7230cc05d24d61b7492b86db24de1b6435986ad0c3249a4a358897127a2564a41927128bf1f54a2f546ba8d60002a2fc6b30d5a225c44a893d133a256447e84bf291e16dc2dd94cd2459186602e8493293a167404584b32756225c025893d12b212fc2db86190cca148c3c0c63d0d4d020e0418780a73f068c02c939e8d7b068c38180048107020c37386bd10171c3439146bd8106497435e870f101648b21fcc3f907fa06440448029005a517c8b2851b026612d24e2c82124d1202e147923d0f131f1439246bda9ba49c4381805d091a1b9c38f87a10f6e1f14936923d10960a64147924d245a22e41258283050246ac1c982df28b616fc4ab899d137227143c486bd10155376373870b0e3e1f1491e8299051e493491683b5294d52ae4258788a92f1c34a46c6eb0e454e7e01885e9134f4f9c044437fa97a4932041d38d24ba017493594dd249a5384916828f247a4e7c36686c10e121c2c936872b291a064404189a706fe4c36a359268934f064493883fb23ae069c8b2838529550dfe935870924da1cac38592710d821b3c3668707048e12341c9930d12a2255c4e8899d135a269c4a288fd0d7e09dc3e782df24de0dfc92b84a70aea525c3f883ef10760d1c1a087a105521d221bfc7cf24de3cd42ce94970fe24eac1bf8846a61b1c24936872b0e1649c43838247091a12fc2db94e324ae18742ba84a70ffa4c32a71d2710c3a1674a55c81d24dd52369388707048e0174246948d24d2520c4a8894f13a2273c4d3888d0d7e02243e78031005a49bc92b91650b520e143fb548da4e21c1c123805d091a5274044888f112e) (ReplayFast.packedGroup 6 0x133ca3f926880434974359887320a201bc916870700d6447403691ab00aa12349268399058248f4146951511fe24f44ac80210e121c2c93692710a6216fc26040218d6621cc828806d235601bc916924d07320b04010923c85834974359887320a201bc9168707048e01ac88e80550e4a1e843df87c524da49ac176872b04ee205ca7a4021a49a52dc16086b310e6414402a925d00da46ac037922d051a545447a89cf121e23fc49e89bb00d6447417087070042008c38e94b50f421b5c39494f524da1edca51926a90e71acc02a925d000a135c268926924ae52743cc916510e61bec3878709245a49b412389b5126248f2439c87324b926b64e889ac918309dca3984c08d67497400286b3118249a426b84cf20a2495c675c045012d230600288c1136a495c268947f20a1272606182ed113603bc452c9cf114926d639287c51e6a1bac39186cd0e165374a74498f938626d2460d47f1181252e15986dd09f253b2460d23d000a414402e84d1293a495c3cc916511821bec3878709245a49b41238931851e0b8c13988f5139e22348eb81a7010d206602e819502062062460c87320a122fe9f2833091770734a7948a9804a0402439c00509a2523492b4819873e16fca2194868e6b091ca8046b3a49a1acc3858734902f23fc49e89ba8f331bac1ba479791ea273c44680868e6b514ca5946b3939249c21bac59f1261020e45f89b711250016041800506ea01dc88e807120a201ec8d5807d245a1c3402a801300461acc9348735247a525c92b94c709161e5c3e2926b0dba53044a5894513a2267447b89a929091e5e9cf871e8e6b1acc93481a3051e0b84003939f00020e7c447889524e227444ce89ad128a23f448a80e30d6e1ab438094c124da495c258837f09da1e843db833524d621843a346b38e1a514c93783b98bae539a1bac07b00e201f4828805500ee4474916924d052246ac0d08399000e48f4004870124da1efc1ba437f8e1a50da1bad24d0e1a1c74160c6e92965002614893f2800f091c170800127e209c2002c08300aa4974004800500da01bc03591ab245a44743838007013908360818199001f15fc01d8122800f5294a384005810641441bf930d01060024828800f245a49743838375000a001c91e837f00e601540108013003e00748eb81a722ca51dc937820d0582539a1bec6cb0e3d0b062ed8814841b4144a4e8707048e123479a8f3307260ec41db83ad24e21f3c1be83ef08fa050c09e84290b361acc1dc820d12960b044ce89a911fa1afc13b872905be0a9a1bed11d0e0e091c79a8f3307fe0df4214879704ee23fc49e895902c249b438487bf05f21cd43cc4797a23a0b7c176926d0d7b1efc1a3400780e6447402a828f01c623d44e7888d01165274003926886ff0014039911d06ea4974007922d0e0e4144004805506fe49a435e923d0f2e253c4e7888d24d24144044802d22ca531c93483b707f60e14a494797a4ba0584a64926c8d7b01cc88e8055051e001ca2280e286ff4974a4e80890e0e225c44a893d133a256447e816124da1c24071923d0f7e4d2c38f40e3848e0a3ca484005a0a246aca30800f235648b4004805501c64974383848d24d216ec25f894f139e263c4469051000a02241cf802d24e245941bf91d681c7475c828949d001e01fc8d5837524ba48b43838247091a0154009801f0112223c44b8895111a22444e8893d133a273c4e1894512b223f445d88e328b612fc93885b701c645941dc813f0c3607c4348823f0422057407e82df04ed183e3ea881086eb064492e800f245a1c1c8288009091a01541ba81cd02e207149349165005a022444b893d12b212fc86b949286eb064492e800f245a1c1c8288009091a01548d5807f06ea49a42dd84bf129e273c4c791d703ae531c1bfd2690d2e183c412857524de1ba41c2881886eb0644a4e808903a645948d581910e0e123444b8895111a24f44ce89cf12b223f445d945b097e49c42db80e38e16038c1c988170d8a1c8a071c1030e0e091c13b815f05be084407e400fa0a2002402a802100f201d4007807923561e5c9348075223a0024387925d00aa00842dd81a31e6a3ccc1bf80e30006459435e83fb07fa09fc1ba837d08ca0b7c214830924da206e298950d02c11af61c983b50d7a49c23cbc07923565184004949d00ea447403c91ab0e1e497402a802106ff123479a8f330112225c49e895928b60584938926d076a0fec1fe827f087a1194184842906ea0d5c8b288170b6e038a007d25d2356414488e800f24d2064438791d706fe0e4c13f82df11521c0c938949510250dfe8d5911d23ae084c79986bd24e20ed413f8b4108da087a071c02d0206038c044400f832252740e991650206022407185b70b7e49c41da881480134974004809d00de01b4035911d00aa493439294bd032248b492691ab073207448eb8ceb22ca084c3df810302be49b4460947902c1002692e905100120dfc9268055001e01e4039922d223a5274a4c870705221234a23808d05be0b841768897112a48f4936893d133a1efc384895911fa12fc04894870b6e49c41c987990da6205a007d49d249a01548d58797001e48b23cbc1a12a31003e92691ab0342527424680550026007c03a911d23ae084c044888f1122003c4e889c3128a238c1dc813f03e211d411e43f98dce))) (q (q (ReplayFast.packedGroup 6 0x2f42a1ed42f28792726675806f00e2011437584b3096219ac276861f288e2724917c70929192726002945b000a4ec44e48213039e5174917940f16c6150c5b4544799d601c402286eb096612c4335861f000a516c9d8821328ba087c110846d08ce18f41a387c50a4551165a48543169d46861e1838d288e4684a2f94450a562efa917d24f285e134c91f828d245d517e8b1926324ca14b4a27545d800a2d242a186a9169d4946929881d24a1493e92584d3249d516e8d684d323513cc67978f310c99513e1b38baaa343468410991cca88f469410991d0a88b0e641cd91b08c3f187c04e544389ea4f5299dd3d50d5a4ff230fc61f00da4e1493a8041007e4cec002461f80da4e1493a8045002e00144e981cb030e062c235861f263150f61c69163249648ec932847306ce3362a17d22b24960a3491d53ffa236133488c533b83962f8499d91010a5647529fac7bf2a0d496692c939ea7e713b427a84f724aa498437884b0a7771f6c36b53b1a3b2134c8ea527580da025a4efc3c9071a458c86a89df24c9459e34c8dcc93932724915911b22c643549318061014207cc01982ed0a5a4ec24e4d30d09a6448488f922f22ce436493a80a103e600cc4e453b181de030c44e88a6a71f4ebc38382e124b14d163469318a6772f849a2852b223e43dc99d909ca68b497c86a916326771a540f98be7164e4c9e3348208a24314ac2949120a60f1994353527181de513c139525992b223fc13950518e2a0a024efc1f306ce320a4e9c9d324be133492c49d389b2134c92a49d185da544413b4011916e00424e7c05927e9001e14780069397019ca2e49c383d24c9a142c1eb0509270637f9050937f1bfca7a49bd83564e3a4dbc839260d26a62499270934700fc049499d80d6024a4cdc1d328e90b0638482c092971e9c4a540e380b6038a4ccc06529ed265e373945e932b1234a2d499380d254520c6c1b30319264641a93ba83fb07840fe49698ce64d1241fc82f107d096e122825a84ab091412a4259848a09620ffc1e103fd08060f0820083f707840fd44a38916128a254c48b095108660f18218842b078c10a4277848e09da138c24704e112fe24684be84e7091c139494188da4cea426c831109912ee24684ba89831234260410592820412496c941125923864a088e091ab250446a48c99282232248bc9a3122d24f64d1896890ff24f443f48e7927a239a44bc93d112d21ee4ce887a92af26744ab48ad933a22b2451c99d1145029e4de80a692cf26f44b3495d937a257248ec9cb123922be4e988ae90f3274c43c496393a6258a499c9df1265248e4ef892291cb26dc47244e9938613a24bbc9c312ed238e4e188e2913b274444e4351939e0d42437c9cf10dd1f4e4e087d292bf26fc3e946bf93521afa317c99b0c5d24de4ca862e926b265c3174933932218ba48bc9990c5d22be4c9862e89d3257c274440b926a102a44cc937081521e6499840a86a3245c1a84105915e0412053c899014d004643c801090ef21dc008486f90de004243dc87b002121fe43f8010a75f1c1c034852b27f94eb60f4950a82c3018c0b053ab83a651da9d4c611287912660349486872312541c842578dbe095a086c49902194e7e03493fe892f125c9d64847906a211a10bc687042d4e5e24993aea68f11949a3538b89264eaa45cc07911714dee03d938a91a71c3c9d4484583d2234a3edc8370fb50a9e12682a68503092c140427f849609fa275c49709d5081e0f48206841307a4104420f83d2083a135c24904d509a6124826884cb092413242678492099a13ec24b04f912be24984ae896b124c25a473990721ce2421c8351089210641a884286b720d4420424f849e0d6a2b9c4990ae5098e1248262844307ac110422783d6089a10fc1eb043d212641a88488963124c25844ad892612b29b8c0792971435e12690d6a6df01d4a72534b80fa4dba998c493272d4c360318069222549c628a84b0a4df15a42f0416782ce009a936c6af0f150b760e493b085af0b5c20882dca4d7043c0ec49398c5e102c49c8998a4d31c5c9c1525d80e2495e3899382a49b01c49bd49c58de2271230fc68d0c3d48f623493309273268c49c522d86ba050a47fc93d11fd251631985e092630eac21444bd808a0f12253c18b004a03ea252c03b091a23dc47f89d1127a25144ac84a5094e12fc25e85830af619fc273862f126217128ebc01501f50a161258285043d0bd612583b50e3209fa141c24b05060a041d582f4929f253c4e7888d0111225612588948baf1c5c2eb51ab934225ee4e9897a927f0d740914479927e11e2799c48d1e6516962d2942ea2cb122c253511d892a01f49b84275848e09d286bc73129c14146123816105da522279ac02d035e0232799c5bb097d26ee1239468936b17044c3c62f1263261c4e58994921f02b432648f58062022a460c43d0909225638c94d4898f200c62b4021a7ce0232002c0210e1a125400284c720a10ee60e785b4800b00843868495000a514ca4b926f24ae13741dc926890e72254198899d1229131603d84c48b27164c32648178cd616ba394c70d0d671254263c071098d0b063df872080431acc02a925d091a21cc828806d00de01ac8d5922d223a091c38380210e121c2c936927105da14c42df839f11810086002887320a2008492e948d24ae) (ReplayFast.packedGroup 6 0x4dbc94849bd83aa0b7497f91c7244a15fc4de936b22c948b603580bd012e010c93d809d26de4a4414492cb03aa4bfc4a4c4cf11df4e3497848b189da156205ec06b017a21f667592e2817b02f492580290086010401f927b231643d4372811f813a51fc0c881cb259648948e3836303e6040c08f8258824b22dc47740bd80d64bfc924918b26de4a4467592e3007615fc9258043007e49ec87a86e5013a064405e92cb06c6096447788b7245a049205ec6e50afe00ec245824705ba471c912810300ca26f4458887d116e21bc4788949279a02f4254524b80d6025a924c06b0082025a674c3c907860e64674522d83e64892915c03d22ca09642ba922ca3bb084c6e68b388a4f24941d245218a4218d429350f78f36372c24c802521ed4146383806905c614a492c4dcb8e0e01a43cd94bf04e5329e18690508b37329c2dd8dca8b27166c2c951d98206065c0af51d58aea0d740a04f3380ce3cca398c3f308fd0b16162873122cd474e01b84f5236315344ba897326c64f4499d51af80c60584172950ca35b0d4c1c451a9854a1b5a8d3c2130b7e32ea8c7d47b02c1459e05582a6a2c7110421e87f4a2c3463c8d440f180be03c28a8c28d1325451e38491258dce1edc38f40f1842603c2891c10328a9446e645854ca22f0b7c1a151018cce0d6a1d6c3ad031543e6030938e82b3056443a50f78726062a6bac6e122c930ae1708272939310341e348e5808a187e37584b086cf0b8493841d983b2027211fc213185507664e488e52342187c11f81d9007e434c0ea9117220243e4889839906ce53fc88a4367800a064488d81d103aa0d9ca64912086cf445c1cc90f70206446c033939f12aa50fc0b185bf224a1c2ca29838d22460d9c6ba48e59392468411f81d9007e187c0ea800521a64f648d491d5249648ac1098399168a23945dd511f88824c226ecc467043d27268d089c92236187c87c911f0b7608fc00291010d2a1aa46ec4dcb8b7e49e2653d1ad0b7246c24e4d1a1047e187c00289c9194e47646e591d4994f084ca308dcd168927269ec91a891cb11ac10f48ab815a0352450cbbb02ba2f9211fc1910c3e001445089c903a207548d093ff235e017c8a38213115608fc037870f11ca529ca298393071a329c295925522c64994081803b06ce16140af8123116622f2653cc9b07c2329a11fd1a1047d22ae92584cd249108fe8d793ff1392451c10981d503a20644455838d047e150c295925522c6492c93283670b0a2eb430b8bb0847f2d2410f82211b9a1034233863118024c2411f48ab80be1ba4455852b24c6458c925922b0582040c1cc923b285e057c170944104e122ae5ff8b49043e105c20684671b86301c1c488ab1002494a8a3d1d3099a4752450c005114250f288ccd5f02ba3512869c06f012d370e385860e95572f140ae8c1093bf2f1c0ae8c129143076401f8005234222840e881cf249e1bac2598133000a187ca2d93b10426517410f8dcd08d6119c4ef48e580de0a163878284914346840ec803f0c3e001445081d528c60e3437584b30c2e23948ea915123a24774295944e91cb2aac109838d288a087c2358467102a23949284aab871a46a48a3852b1755277e40a88e59156150c2958bc5073a499a455cbab07ba2f42450d1a103b200fc30f80052762516c10986eb09662284917926291434ec45a4821f1b9a10342338c01041608fe5e88239165507660c8861f000a07644ef81d1047e228484e911921ee440427a81f317be2c9c33982089143187c0ec89df03a200140c8823f234222849ec90d49143001430f81d913be07440c8823f234222ac24588a100be028401b84f517c214ac8b18dc30206030c44d889f10de251c35a93d49157228402f90d322c2474c92a80a1020600cc109848d0a5603b44538aab10e9228685b91a9234e459c050803709ea14ac03180c31136227c9e889472675152635693d4847f08fc8d093fe847f46848d7805f1142133429590d322c2474c050803303e6084c07688a71156227447280c30a9208fa450c05f24aa43548ea8dc3006e13d405082130186226c45088a511ca03b42a1823ea35f46a426691a693bf07648d780051392277a8d7c005234207644e486a928c1469603794809b9714ac2dd8dcaa31f16ec2de9266991725dc4a349d387322eea4e4d1a113a5076602289c903b2427464581d103aa518c87b9101222e448c1c681f306ce320c9d682090ce612ba645c1d91392277e88f861f21f2468488d85bb17c907664e48045000a46844ef91a11916272400280452342187c0ec85a927b2497c925882924c9277e0e881d528c64f644ef5147a28e46941b391aea2cf42dca36918e93bf0e3486a91d52496458c93293f313be0d9c10486731ae5322e0e786a91915373634682209b8743548ea81f322c5322e00289c9008a187c645852b1b99322e86a945f19164fcc10486731b8537366e58dcd22ce51a4a2f546d83e6451a645d0d523aa517c8b181f3191551a68ec85bb231d51865f393d928bf497c34a91d4a4c714b429592628b5316a44d249c9800a2724a1ed1a12236134c88f81d528c6445c4139122a34301c49c249c9808a1bac25984b10cd6187c0028ceb00e201bc4e481d103aa518c30b8725291a1c2438591a1288a087c11084670c7a148c3e2875d287a14aca23cc0510c2)) (q (ReplayFast.packedGroup 6 0x3fac25e927b05160a5414b802f25224ad4965936f26e21c3c89f91c7186a0b34141807d25e2284443e80bc9423004484c84d509a2284205ec057017930d60089099097a49ec1459291052a4ad49b7913f052e4b2c9b891c7260652bc912819b042630d417d821f0022426437592e3052e4b2c145929115f22cec1298b3f07e24d8497884d1168930d69b891c7002242640cd936f0e1e4e9c13f807d25e244fc298834107e62c2a43ec011213217de0cd9224897b004484c832f25220a3c95a82c913790cbe37694ae817b253c0b04011802202f4a3f92ca817b02f425e832e817b00fc2fb80bd0022025c1e2806b238e48948ee913e897b17dc05e83c900221bac3cc94fb27ae12f48c592910786185c8e38197073230d2197d0f50bee02f419792fb00224b8c29084f519de13349788071098a4684a8991c70c2a462c0cb8c3a8bef0cbc97d887d227e17dc5b180bd817a4ad47f78feb05260a3493d9123252121f6035950300d602f419792fb10fa32a499dc043012d32a695a90f524f60b5c1578b790a862e0a43ed38d25e20cbc97d8be1099a21f2197c01126d602f495a933b25220a3465493f327b24ffc3d0882708e64c14374942f227e01ac9c6855725e201a413988f912260cbc154933f21ea0abc93d942d8086099a99fc06b2a2600fc28b80a9281250b407d930908da4cfaa17c0bd256a4ffc23987a126764a4465493f3051a4dac0308734a7ff32a42ae53d999524f629f9c0bd256a0b8c98193d98f7a1572654d33b252202f495a8827260a1ba465482e326064ec6384922d8f7a1c72654c0bd256a004441393050dd248b499d92910d3a0f242438ca9271a4bc4034922508e20a349b58734a45b1e843d5922d0e3932a605e92b5244a11c494883c900da01ac8e383c3044244fc1cc821319514cee387933aa71f01ac0548dcaa6d71bec99dd453104e4c1293cc035055e4f3293ac03b06c60962935c0430789499e032839904e9499637b8268a4c71c3ca2952538c621792927c445268148b63849302a247010c0378284937b1bb413345f78a5648b22c0c03d0dca45441b1857f929a220412c4011a5fe02f495a80110bee4bc42c0912324f626f40148045008200fc971918b21ea133c2bf82af129149360f98b1ca2a315fc8b25123808626f693a801092ab4bec34a86a916d1160603680bd256a3fbc7f5895524f6010c2d892cb051a16024aac28705264a449b892ca8bef0044036938c8023004487a803f249e471c4de913f002243d401f92ff0bee434c94845f78b76017c01f80bd256a1c1c2fb895512b250fc47f9151259602740c881cf244a448c8c545f78b7612fc2fb84cf14234bec97186eb135126f600890f5007e492a2fbc5bb09a612fa008d2ff002217dc89f49498dca4f349ac91648bef01ac05b80bd256a025c022804325c649ec16b82af12922de22c0d291050b1c3c37694a7050209a491e8266823f1be41344011813a02f495a80df238e4bfc008918b039e489496584710426047c2438b428243106416c411f843e08846e684670d1e2f345eb85f717a900460c880bd256a02848e3805f016e040c019926b244a07cc008927b05ae091415789f70182227c43b4011a38e040c97f80430912025c98280710b024bc42f38121091a16ec5088010817b168c08f929100de02f489f92fb137a4bfc04b809d008a00fc0e592e30a4243d491291c7050a13d41098b46937b26f408f929100de136443e49bd823e4a448d2930300de02f489f89bd25e2018c0b0853112a6513492690f5014203bc16f93a6a4a31f24390524d823e4a448ecc06f2a05274e37c826693971a542a740f181e248924dec11f249a4a4245ec2c904cd047e45e806d023e025c16e8043259649ec1448b5e917b471c91689bd2316494497f81990206047c05e913f0e0e16ec4e58213244916c603681c9012508361e189d2823f02742d8927b023e4b8c372820d28fe4b2c14489bd231600ec1b1825911d253e405e913f00c2072c91291c704260e648ec45b1937a462c08f92e30076122c106947f259602f489f8061048e010c1e291c7244a040c1cc821323b222f4376887504ce028416490f4823f494c97d820d28fe4b2c13689bd2316047c93d93310df2145425e93d721ea471c1e193ad244a0e640f98b22823f26f48c5925325f60834a3f92cb28c64c1402280390dc60a24375811f135243d2106d2ff24a64bec05e913f00c2091c4de918b0f92498c97184cf0afe4bc4038870d012e1c84021803f0dd249ec87a93050b620da4050820d238e0b741c68bac841b00ec245810300220832931d25325f61f2405e913f00c2091c4de918b008a1bac67589a905821c84038806d21ea4c0c37d92f1238e0284019848d0a62040c2dd925590fe25642605253a4a24bfc269922ca4a309b405e913f28fe027496581cb244a471c1e1847504260e645dc8dd916812746296870113a126f64de92ff2493074404e49bd808226f48e3806d29f926f691281490bda010405e913f042626f497d924925e2179c2dd87c921a6027494881cf25960f0c1cc8cab1b9a1572924c041249126f602080bd227e26f4927d2f1249301c404b522d8e524bc24dec1490bda12dc29585bb0bce2ffa05ec06b10fa02f4035809d012e00a40218041007e49ec8c590f50dca48b44de92cb0512) (q (ReplayFast.packedGroup 6 0x44fc02b80f10e1251d493d828b285e30d4978870729124ad461588fd2796022ca48c4d509a24bec971948f8f7a50daa17c011213251d493d80f10e1200b489f805729124ad4a2d942ea913532407854758dda03c4a30c7090e45516e14a86e306d2021c91ec8eb04b148ae026933e86130c243924fef8dca48aa477c68f26311e3e0089099006215d42d088ef22c912d63ec824e88f70a0491e94a6866b26142e0430b809612ba184c7a10022426489f9489256a03c43de92fb0f1e4b2c23d830924f60a54078878f25961c5423d828105be5184008909900ae516c045889112260cd423b922486133fbc7f580f10e2a529c1d5828106160c2421492fb0dda0a14a39837b00924b8c290826521ea10fc22684f517f62fe44298bce88f71e3c9659371238e5184008909900ae004c03e92f109aa14aca3a829524f611ec376933f04d202248c5835d0706223c4488103260a22cc4bb81230a9a15d42c284ed096a4b8aa3ac01121321354a30947501151e3e008909900ae0a64239878f00fa01e497891c709aa14ac0d0800128eb22444bb854f0d3248923c7c01121320a6407887151fde3fac14082df066a24549e59475005200bc3c746bb92260cc20acd3fd097603b435d8158a91303c417f871527eb1efc9e193f501e1521e015808aa90b00aca3cc057011551de08383810285517e026838724c94f661c18268a6d7014425945d38ba617343264125824a0962981c4ed27a923ee37c89a88bef1b949ea93cd09da0aa4a0d42838dd626a2078c0f126d64ad41419303002242647f78feb0bee4bc402e945f11f6135c26890f525fe4b8c9ec888f111a4e443cd86b725221c3c03a947324f649e4371942ea7b31e648c58011213243d401593d9010d51ce0288284a727013c2d449a9809626a24ddc9671269234e37192788f1f0a1493d46b78e0226ea2fbd46901e34dac95a93030022426489f82e50d6e4b2c2fb879b114a1e3c9489371238e03c429893928bef1adc9659461002242649b592b500ae0a0c981888d1136022c04388d321ea02842fb918b186a065497891c70dfe14c49b88367252117de46990f500224264a3992e309a213742fb92f0a8e75184375804f267e12c493d84ed055e0312469c011213223ec9788c352316011ca3992e30f324bfc26f86eb11a551ce47d92f10022426426e85f7a5fe13142fb546180224264014802f005a49ec8c5933f8dda1dd61c082688d6f004484c936b256a0a0c981947721ea1adc014802f006200b493d92e323161bb43cc92ff03721dd4446800109be234e4d492fa8eeb004484c879b27a21e3c99f939325211adea3b90f5002242649b592b526060b9402b828328ea223c44693910f364f444d9878f25221c3c99f92f128e61dd435b87a111a649ec98f878d26094cfe47d81608f1f1c04071478d86ca51823bad36b256a4c0c14182e50022426402b9475111a224448994a10f361dd4615933e8d6f1e3435b878ea8ef004484c936b256a4c0c1728057050600ac0509475111a2294a3980eea8eb004484c808b010e06e40d081ad25fe471c8c584c50f324bc426892e2a8e7004484c936b256a015c14193030a6251cc97891c7271a068403e808725222234380879b01c551ce29892f128e301ec9c6546d8dca4f52a34c70d072150f6380802b28794dae9b5945ea8c31b8c12c545f85062d7aa2ec6e528850cbe37f802b065d0496092812294231c0413948fb8022426450884d100964b8a45bc8b711f5516e008909909b61354971949725e1515616f9258a89f0f0c1cc8ce4a88b199c9b254418e1a514aa1fc70100b650f6176808b26c34fc4139487d8dfe0cbe29493e285074c0c0089099050600a49b0832f21ea012c024804725c649ec8c5828b052a0a5c3729291256a4b2c387936f26e244fc8e3805710fa0224447936322ca1614a17d45326094ffe3e4834891df137497f432f8022426447792b5051e0a54948832f24f54fce376872291df004c008909911de4a44145927b009a462c9c692f10b464bec16693d9834e489261ac011213206540d791c7098a4bfa477c01121324dbc9d3913f05be015c050881b11dd0a0e981828321ea30d49b0d36124f61bb4008909926d64ad414794af25214dae00890990e4a4dac3e492f109aa4bea9b0c01121320a2c14a9291256a1c3c9b09393a8ce4bc29b5c0112132525c2d192e309b64bea9b0c0112132135426892fb25c630ee3e49436986b004484c8c3508f649ec145829725224b2c9b885f78bee471a23dc01121323fbc7f586ed04d2099c2228c3b238e47749488291051e4b2c95a82bf08f5477603c828488f730ec8e381911fde3fac1b9842908f60ec41fe4c3b802242640d0819525960e048c54c35802242640158c3b25e230d489f80570112223c44e8011213202848ee927b05164cfea339290a3bb1c34008909900563fbc7f586ed04ce0aa406284ed09624b8c27a92fb0e421f2495a828f252201f41424c358022426461a92b526de4a44145927b19531bb4405471b8e360a0261dc01121320b3497d84bd227e004484c8fef1fd630d495a936f25220a2c148927b25961bb41348267058e0afc1b98429060211ec9c94c35802242647f78feb051e0a54948927b00ea0a1225ec02b01790b3637f805d005614a44a793fc85074c0c00890991fde) (ReplayFast.packedGroup 6 0x1a9293dc68b24f54b8e4dd84faa59710c432b80bf256b047410052918cc61a9293dc6110d4925c6387827e921b24344b852258a0247564b388d0a38f262c4f3513f8e2e1aca87ac6f704c9275e4eb89670a01426646688c49fdb118c1f793109fd316843b84d75809a098a653c6ed04c930d6334935a933319a4a08495588c60fcc24148f380b6135c383808d27be12fa471c6e524f122a65858aff01d22be23fac6ed28591f0602b80868f1f06b493a86bd91d600022f4c073263516a638382728aef4fa493c424f8212093a078c5a111e5037603988a9031d004602380d6800f037400380f109e2004497844f180ee495a008c0f10e120044a48909885571c24376922c848300842f4423f8b0a35d206ec0dd16bd08f638493f281bb001c078801121320594948828b01ba49ea0b2c075194d0376078801121320a3c95a80098dda0b02003c01121320c249488c35000e0a2ca3a804d24f5001e00890990b524b8c0188c35227e015c07894890116223c9b180070012074c97f92250bd24c1437493c30f7a2552004c3092522004484c913f00ae52242d492e30062022c446879b001209d41c98007111e4e4461a922b24f60fec372835d04b1002600394890022426489f80570b524b8c018808b111e4e4461a86ad245649ec12c835d07f6004484c85a925c600c4a44913f00ae022c18492910df622343cd80f1072609c416f82e127ea4ad2003d4890022426489f80570b524b8c018808b111a1e6c184929101e20374003839304e20b7c1708164800f0904004800705564c641558c35020e52240089099227e015c2d492e30062022c44693d10f360c2494880f10d1e062c03d92f10e0e4ebc615827325f64ad416f87c0800f30d400492cb0322071c91292ff000e52240089099227e015c2d492e30062022c44888e3111e4d8c2f493052932459461a81070f1e266411e860307aa090a003d4890022426489f80570b524b8c018808b03220374446879b06124a440788271000e0b7c0b2c6bd2569002696594890022426489f80570b524b8c018808b111a53e43cd83092522471c4c9839900124bc437d816525960c2494891c70732004484c81a1048244fc912821f047d0906965801121320c2494884f1244a06cc2bb8241238e0e6458142418aee13c4a448011213244fc02b85a925c600c4045888d27a21e6c184929101e20aac236824125e21c1c9d78c2b25f61f0495a424189e2004484c92cb244a06cc2bb82ab1606084461a8107291244fc02b85a925c600c4045889111c601ec0c585d925fe1a5c1ea82408aef004484c92cb244a06cca44913f00ae0c2494880f1072611a400392b50f7e03fa278d2cb2912004484c913f00ae16a4971803101162234a7c879b06124a4427891c713260e6400492f10df605969128191042605942db84c289e3064496594890022426489f80570b524b8c018808b1122238c4479363186a041c0e3922525fe17a4982949913321e3c34b823d08ea090a1f6c6d30fed08f661a81f12926051206ed2cb2912004484c913f00ae16a49718031011622444718c3508de48940d987f508a2118c23380dd03e208f41218213238e0aac0e3869725fd0aae61a81072912004484c913f00ae16a49718031011622349e88309252206140c4807b0b6e4bc438384be81bb004484c846f291244fc02b85a925c600c40458893125e223c9b18c3506124a4406e82ab260a1b842f4916525fe071c8e387e907d90aae2378c35292a2664a448011213244fc02b85a925c600c4045888f26c652648b293d50cae30d43c780dd0366224447193911fd23fb49e6825908620d7c8ea823d048619f410991c7020e071c0a292ff008e15dc87a84f1055624e28eac2a91332004484c85a925c600c4a44913f00ae022c447936329324f542768c350f1e524c05f814529be43d24ccd4992912004484c913f00ae16a497180310116223c9c891d518691fd60089099259648940d9846f291244fc02b85a925c600c4045889111c6223c9c89363186a1fd44cc81070d22090c0f880dd038e4bfc2f4930529321e3ca49814523ab0d748ea5493802242642d492e30062522489f80570116223c9b193d5272230d4026804724f643d405f93cc9333004484c92cb244a06cc57d8c350fea004484c92cb291244fc02b85a925c600c4045888f26c6071c97f85e9260a52648b29493133152662d492e3186a1b94a4ad45f24f5524e00890990b524b8c0189489227e015c045888f26c617a49829391186a180c1e78bb123ab09641c3927a9333180c2f98bc502ea30423fad22525960c24948913f238e0f0c10f839904262d0206ed4890022426489f80570b524b8c018808b111e4e449b18c3501ba013493d86e522ca475412c40dda912004484c913f00ae16a497180310116224c497888f27224d8c61a830925221fd41ae83ed238e041c06e8fef0aea49ec8b283870dc24c121f6c1a107320fb23fad4890022426489f80570b524b8c018808b111a1e6c4479363186a0c2494881410fea15d48e3899922c952260788011213216a497184db25f651ee3de87248b5330d42d4879925fd51d661a83092522004484c828b052249ec99f92ca8b5330d402785a9104a4c128c5c02d09ba454261acc35231550bea3d939ea6d71be49b54c358022426401683092522))))) (q (q (q (ReplayFast.packedGroup 6 0x559c14382951c45559e791828f1c4155960f681ef1cda559401382491e6e0abc209842505b227d2ab2c413084a0b644fc8f551cda07bc0f58493092a3e947df80370e0e01a4ab38f37055e1b9414393cd2aca23a2ab3c6c704cd55963cd8c2b2ac709cca458ea493f307b40f7824b004e1b1cab18e6d13f2099c79b49f9855e27e2ab1d563056227e2ab1c6c72ac60acc4fc556384ce394a535c1ed03de29ac5348026aac30ac47295549a6a639324c8c66d08922642a9ec38304c9546605f81fea3ab14fc32980bf03fe4754a8c55378cde02c4054864d082a5042a90d351008e242aa8fc23904762bda0bfc17902fe009a5f2c38717c954663299518aa2f1d5c3a886d6a9cf11ac34781810445537e36686c10fed05be347816f0441531e40084b90b8214d44428988857b1a3c0b7822285730af420182b8a97b2c941168b42811f1ee404754b5899a136c83753298e5e13aa6f1c5630bea162a4ebc65d13ae5482485c675121510be217831f1bc54c7633a844f10854a0e33a951e97cb1bdc13544ef8cea2f9218bc62d09de1622189c31708320c4a898c1312759379e18e8de385360aea178c2f11bbf33dc5e64da98ac624ca6ccc6690d4d33de42c8bec991b2004a8b4c818cd24caa5f2c12f1217113c98447fb889e4d4428c88468747539c1d1442b8d16185435143a39b4e213c6d442f1968a52d4a6f954307460bc42158443087a2fa43fd83c907e62fac5af8ba712161f9c354855316f22eec5ef8253069a2754a90490b8c2e18540e68cf691431f9c3f48dd48ff72d14a5a94df2a860bc45f483a3090e2d7c21e8ba707c21fec30b8d7a8ff70bc4221843d0ee22d14aa18be9090e2faca518c81067a2f8407e80e922610bc6a6f954305e20fd45af87fb191a121a3fdc2df29be52d45a2954307460bc41fa87fb0c2a25545dd881504de2fb44508be510020f648dc953725051feea6f87fb12aa2eea3fdd4df05e20fd42438393296a0c6c3fd829b16f11fee1378b4508ba4ca417787fb1216237c5a28bed11421a2410c47fb968a52d4a6f954307462fb43fd953d17c1365e491891885e3550c5f494b5168a537c0f1952712aa2fb4418846117222f843c38b7916be2e9c5dd829b063a10c41784d7b8f921aa26adc787263a21326aac465062133de3b888151b322fb2646cbe919030cf45c843a396f20e8ca638be706362d7c64084410cea4d4498480b712aa5554087812f17761ceca9a8ba6990b0fcc24343a3874632046f0884f1bc5320642b885f1bd11c6638c827e87472de41d18ddf10ae379a1d1c4430e62078c2439527090a0f241fa845119ee55246468c81190a10c41a688310536200c205892710ae52f41d14cf7890e0fd422195270e6219d49a893092aaa02dc087873b19ee215c6ad8d7f1b36557c67e4cf79af635546cb8cf72abf0c74a9a555d8e765552aadc465068555662218954aaaf11044aa555588864d923fdc68b0d121184179890b1212237c4f28219109a05243fd86a50c661792989c68908c220249895553887a0fd4241555180ea09f2aa7c0bf0575553630b86a8aa9724741b65549990608b46bd55478862094c1f08370990335541168c80aa8b1bcc1334c8d991a08b46f1514190124502486c2f3121a14da4edc43725961fac46a89db2a410fb637783ed0ed544b6074912ca9bf537caa1c85517d9544642e8de8a9bf2d14a8894deaa77213c62a531382ba21349898218aa232d14a9d8be92a2255065f5953f909e2fb2a9ec78717d9544622086692612210c9b287c32a2154ee5f38231160d54e6a9882f2aa6f01e413e553588620d341e5825306d6546c15e55338de60992a6fcb0704522c9a44cc26f08b2078c2058899124e2424a6f553191be242aa97c43d12a927564ea836c93b354844ec8200a4f7198c93d552d869a0f3c1b6552b8882120aa94c905110e0802a93c465067a1212a92c6030b15548e29d9514aa431d1432e883eaa3f113c9b2551d889e082aa8dc91d120154662738500aa2f158c2f985c4aa2b1a2c35355118d4e1aa434585a10c39222644489cca85309e4a1447538eb61d4c36b473188c61cc2a5ad4b5168954364278cb6aa170fd42435509867e121aa50c44d2941541e387871caa0318f429154ff91122602a7bc669108a4c2402380c9024e009aa7ac92711b553ce30a86a8a9e31bd425854e980ea0c52a5ad4b5179a08ac1198b2717ce112c334886917d25274a73c86117d5539642a8da8a9c323544c054df8742084c17754dd8d0e03a410c54d58de609a2a5ad4b517d9531e5f3822d164d53069a88675059e4d92988c43f06724c42a5fc5690bc552d6a5a885717cd52f61378cf6990b365c1168c84a97309bc1d154b590aa52d4a5bc84f17d536664278d989b2b200c6ca4d999b3235f46ed8dd5100605743f491caa96b10fc33393650ebe2fa2a59c68b0c2a1a92a58c4e70a6d52962ac86a8a9471f943f38d76a943199ca4ec75f26c952661c28770a92b15643535493a6fa14daa48c46309094c86346932085e30d34137889912120bc24f4c83110120d344f451c98e22204238bc717098545063c380e9239203748a05489822a07f2a3ad4c503f950b609c9308a7eb213c6f24917922e279a98dc97d0b0d27a64f4884ca6231194242530588ca0c5297fc669223d4bee2d692f18c76) (ReplayFast.packedGroup 6 0x109416c89f5149629cc11e82b30c9618e453e849b09f214940f58ca303d231f4209841b1c3a08ac2428d1e94fb104c21282d913ea292c0888a73047a0acc0f48e2f009e385c9268e1c94e708f415981e9008a01045398ebd249a3c1a539c6390c96011429282b314f908f6707804500860104ab0870928a6393c7298e5b082618e421086471ce60e3c2d98d168223292c088823d24ae397a11ec111149627d49a9870914e608f426884d51cb6523c731423d80520174045888f26c64e4463d8e530dbe08f263dc02903da07bc9ce804d1cb6393c11f94531ce529ce4fa80190036104c21282d908360a3c14a82991caa394ca7582810dda55b211ed561279a394a088c2b3149627d40148413084a0b6432581e90c72108411e8251048a1b7c14a927911d223c49e5922d1a7e148c539848d00ba15dc04384d109aa3e747ed804f071e3b0c1b48c7b1a2a02ec088886e94e7192c31c8523052a1b7c93c88f1279623b444f88e9048a0acc0148413084a0b647d68087005207a45bd8b1d13ee13dc53980bb009e21bc0888ec29f5b002c02b80c509ee55da69fc23d052a1b7c93c88f12796292c4fa802903de07ac9c68d3f0aee521402e805b1d3255ac7a44d3f8f7a104c91687090566109416c957b09a21ef43848d3f286e3eb269fc7bd0c72104c42487b1107a34faabdc6390826212414a86df24f223c49ca82b30052109416c8fc70c9618e4a1b85251f3213e42548d378fca34da916c2950dbe49e44768913135e48b4374870905661c743d0874f10c20cdaabcd5791f6e137c7dd557989aa135c7e7522d805248b402784f709da0a5436f927911e24f2c9c5859d2aea3b0c7e781af00021f0426b95779d3a13c47db55758e12523a916c6e90e1248b45395573a7aa55c69f3808aaadf1614699556b861a040211eca4b056608f4ab5556d8da652b2ab5d47b0826109416c864b0c72148c00284f716f51f6e2108647112a1f6aa75c4210c8e394c72c86ed0e1e2254a75556993624e549ea55658f9a21c2a75c6d70fb754f43ed53e581f20c5268bc58506d2345a53ec4f916f5292e212841b149629ee9a9831494df0ecca254a6b83da07ac0c881ad032a3cac76983b30309292e5258a6f14fa39a4209842505b227d4535956114f53ad60278eb494f707bc0f58a7b198929f65378a4b14fa39a69d3956694fb29f4209842505b227d45258a6b2ac21e9c12b88ed135e244c698894b03de07ac734956113ea013c0f781eb0202104c21282d903d239ec58e81f31d0129f65378413084a0b644fa8a4b14d655847298e0f052a29f2638c059032a53aa53ec413084a0b640f781eb2aca3312537c413084a0b644fa8a4b14d655845378e5318e20a1c53e4c718dbe1e9c01493cd11da244c5468d311c9929be31c864b13ea01142928413084a0b645258a6b0f4e55840f781eb14de31c412b88ed135e244c4a58d311cd303dc7494d3185ca0cc2638c04503de07ac79684f91a1e29ee17280f71d0929be0228a6f14f63cb2537c045050e2dec27c8a6e94d7558432586391cde3ce46388e43008a14947d484f919960a1c5354c719cde192c0f48639052a31c46988ecb009e14947d484f9199534c66988e6e9a7304049cc4a4b93ea104c21282d90c9607b40f4863903de4e74026852514963ea47378ecb09f20acc63e8d3183e63c5a535d3a71eb1292e31c864b03de07b49ce852513ea013402180290826109416c872b0f4e29ac72d8e0f1c9e1b745258a7da74e3952525c28f149529ae1598a6b14f713e46878d390f0e34c2535c2b31c5e29ac537d3a71e8929ae171828f19892936171870100b60cc49f28272949707bc0f582e30e02016c13988f711f223f49b1898f2796462c3c58e690202393429887c11cbe06542628e5093eb104c21282d913f227d4209842505b207b420d863903de29bc5259561149a0c44125802726ca29f44278a7a949b55840f781eb14d629347f182e501ee3a92526ca6b03de07ac08081ed03de5524125802709262932ab2c2e502023932ab0d5652ac239b2525ca6f13ea104c21282d90c9607b420d863903de1494249802704960c44546954914d655945258e6caacb0abc1598f36aa93552417282e11eb1552632586410c72191c74382e327312a360f781eb020129be4fa8413084a0b6432581ed083618e40f781eb1eee395c7bd8f2714de0ad42928493004e092c1888f3d14d60bb4538c1011d1527d6209842505b2192c0f6863903de27d47bb8e5714e229bc29185250926009c36886c9245929be79382b503da07bc53784f91ece124c01386c9096129c672b8f770c9607b431c81ef04924e7401385251ece13e45044a4b9caa393472982e1056229aa4fcc1ed03de292a4fad5650826109416c89f903da07bc4fa82b10566394c1248a71004d29d6295954894e30acc0f781ed0562394c9ce86390c96149472a842508364d4c1878e4d14e20b843a28a8294e339542128413083618e41878e4d05c24d945464a4b84ce0924363802693eb104c21282d913f255944fa86390c9614949a98a4a94df07b40f78a6f14e2009a539ca7309ee13cc72d4a739cc613e47ce4a4b884a07b420d81ef03d60c3c5358a4d004e29cc525956914dd29360f58a7514e22934ab4c0e91d2613e472649f58826109416c81ed03de124c4fa8026aacf)) (q (ReplayFast.packedGroup 6 0x65475f415f82220cac14c82af001a07b40f781f90a9a25cc9e893fd0dfe057c9ce91471e7107e60888299051e0abc0f681ef0a5214ac0af939d1e463ce4734830d1d09057e08882af0552345c006864b0c72147c1fc815f02c73ce47c9922b1d95057e154810f03d2321c08b8115103102969b188750226128a051c05902060654044888f111a22449b1889d29f2244c9ea84a3018a031c0b1815f06661ac435a85830af6047405280a303f21a0c22a8351127131fe26d8d1f18fd34fe69f8fa109b63f3a69fc4dd09be3e7269dc84f1a5934de0ca8ef09a673d3426d8f448f2f016c3cb86b69a4b3f5c26d8fa89a3f4d64a2e4d19855e2dc21c0c1ed03d201341c081d30279345e122800c951b0c445464d15805600c472d432d865a34545bb832117b1345618f832717090cb65b88b9d065a2e3a66bc29505323caa651d3c101891e763ce8272991f00bc0158e5298ff0a544714be5809a2f9263ec7090f2930fe05f8b70987b144c2ce84ac959b4d4c7424abb8a564d4c7494aa1814214c48d74a7f80ba12fa53ec1ed03d2013409f4a5b9ece3dbc504c6f10277144c25841119cae192c0f6863903de04ec088802709263d9c52d8f6f0a3e13d45044a5b827629c41cd800c9467017414b8a32948b0a44519c1b90119044609d8a71001a0e6c5228f730826109412482d30daa092c09d800d0dce395c325841b0c723dbc0888f670a3e13d43b587b71ef60c4453f8acd0f0e2aea088c2491e4e104c0f484210f323ae4259859d1efe0e3c1b48111146529162f6813b14e20034373841303d2190420d863903d61c843e186a11ede1a4c5228eff090a296c1158aa094e71c843e18f6e94e307b40f794e293eb212c6e4413b801a04ec122c7c30e4904ee006813b1ece1b9c0f58f6f10163dac266824490331b9c31c86471b8235cc2d987ef28a61b2c3b747db9ede0e6e37383638f861c7209dc00d0dce0144022804f1e4e389c09d87db0e463ae47138425083607bc0f586fb0e121c3c386870b1ef63cf41888f6b1f06016c40c8ed913ea16dc1b181cd28960e4c24c88fd12ae13042988a7086c73e0c79e8eb91e4e104c20d84211ec60e241df83630736335a4fac1ed083610840f58187031e07341df47db809e3ae40228e2700523dcc0d787db0e1e1c343858f3d1ed63e0c2dc88f28fb7011471387db0f8650da3edcf731ede137c35ec1eb048b0bc477f413b851652bc79e400d93ea003409d8f6700a201147938e27048a0a2ca7d8f3c848b104c21282d913ea00347bb8e5702763d9c35e80511e4e3ddc72b825711e24f2c474879b009e3ae40228e270052006400d81eb14e61f6c1228f6b0e1e1c2c02e8f3d1f06126440c809107263b647b181cd289529ce72b8f771e4e0ad475c8413084a0b6432586390842148c7b7938b09ee16747bf838f06d23452122c6eb1e4e3ddc12b88f1279623a436f82451d721f6c7b5948f091a3ddc32586410c72191c4db8f7b0dae1cac37f95648fb7131463d8ed88d7b01147138f730d7a135c53946bd808a389c0278eb91ee606bc0288f27056a07a432086470d7a0a5c14587db1ec63cf444a93710e1e3e0c2f28ed9294e16f463f8c3f1a7604741f88d188d7b1af412b47db808a389c0288f27009e18e432385af19920a2c61e413b801a395c7bb89f50826109416c864b0c72126c36e84f90a4a04ec15a8f27009a3ae40218e27093600a40f486390c8e1f6c63e93d5128e253444f889704ca1bdc7bf85b30b0a3604647811514f931f62688a728fb7010c71382610fb613444058f6a8fb7013475c80431c4e00a49ea8947129a227c44b87db14fb0224005811101851f6e0268eb90086389c0d38efe827718e4325849b0a4a003472b8f7709f227d4209842505b204ec021804d1c4e1f6c53e8f6319960a4461ed2631e7929f63ed892f8dee54f23edceb9093618e43238f7f0b6655ba09dc6390c96126c292800d1cae3ddc27c89f50052104c21282d91e4e1f6c713805314fa24bc09d83851a66212469b8f7e94fb389c79384f91ec60a5c6654a73a71a3daa497c4f90dba24bc0c881d3038a3dcc76c84dd00b2269c9ea492f89f21b740f48c3d028215d4254894d1102095c0428d248fb707a463e80411d7204460f98efe801b27d4209842505b20444736800d1c7e010cab087da912713d45bd47db80823b1c0f4924d1e25038e0f5800f85e23c4a006c1110826109416c89f514e63e9400d8019005239b46518f37009a3e946518f37001e0034268938d1f7d003e376864b084a106c14782991eaa3e4438782810fb61b5c39c8165295900367d28ca31e6e1bb47638a7d111e2234449936311661e6c497823f1fce00346548fbf001e3d5438782652a7a529c1ae8f91072606b4a35400f83de07ac38380e32ac50036376800d00ba016c02c8fbf1eaa3bbc38688b9098a09947c88fe106ba06b40074a7d94fa31ec0458fe11dde01742628fbe99470a5447188f127964e347df805d09a2022a539c02900a2011402795611e6e38fc763829514e629f47f0802918f63bbc2628fbf00ba021c0d38f1298f701640ca808694fb06bc00087c109ae3a94a348fbe94e70a544479391279a095436c86e306ba3f9c53e8fe114e651047df4a7d8826167425688470ee129ce26b8cc894971ef42ac423d81420312088c1110826) (q (ReplayFast.packedGroup 6 0x10c28f8a71004e028c9a9830f01720304a6b954881832a0c54384f50a563a4a05cce551c9a14ac1708a8681471254000841303d2106c0f58e5f1f3213d451e8a571e1607cc114822b1d7e289c54e81cf08fd021e02189f880174d4c7a68e630002044421281ed0826106c0f7830f1d3a0b844ff89fb004e010c1698d19000900060888425083607bc0f58d17271a00047db80a31fae002c1888f4d02020b8c74e85311729002e38780a3084a106c53d82808003077c0fc8087271a057c000800b09ea29d472f400b95763e62000c08703be07e40af85410a7a0444276938d001a192c21281ed0826190420d86390c8e07bc0f58493273a0b4c1fc8163065e3cc47e18295055e02e42968911122a3a6444e93912796040412a808b00020c44005824b0182009c08a804f1d7d0cbe32586410c72191c0f781eb00ba14a42958f3927320a54157810101160b7c439416382c6397a0fcc1ed03de323c9ce8d1482bf077c9c6815f1cbe1354088808709da003437384130c7207e437d86ff0e0e1c0c7378e551cee1cb43db824b0ece28340a341f980ba4f8c9fe828f052a0a644ac8e551ca6396444b922b26e2022472781951ca1057e0ef808709da04449c6800d09ea057c7cc84d503f20fe47d4832f051e0a5414c8f4506623cb20fcc111271a021c27a815f03f2077c7cc84d5001a109420982d318061edc7d4832f051e0a647a283319f0e48ac9b8845483f31ed4088415f83be0444043938d001a10940f6841303de4e7416981ef03da4e7432586410c72191c0af8f31052a0abc666415f89da0fe40f781ed273a07a426a8d27055e02fc79c815f1922212cab38cd7112a3cea0efc08709da04449c6800d084a07b420981ef1c1e38cc27a8e2f273a0b4c71083f9055e077a043c00d02224e340f681ef010e383c0fc8e21273a38bc8a383308667133401b854d23a625d4005889d01890cc671984cd006e07bc0f58e430f5a14a437f8aa10b06384c4ba897302024d8c4d982df24da4f520fcc0870826109412882d31c1e0444157938d1c66028c0efce430a522df2051d1470019021e00681111a2e4e34373864b03da190431c864703de028c26a84db2af2397c7cc8799273a3afc7988295055e021c05c949f1f8502e60f781eb0f5a34c4198948b1d31021e0158911122a22749c893cb018a031c12a800b022a021a051c111001a4e3437381ed03de028c72f805d01720a3c14a8e551ca64e74a838d151cb61e843db91b102c714a473740b980ba07b40f780b91ca64e7468a8e5b0116223c9b193d50d5a29d49f140b980ba00343738111005e022c44889770b06527c73740a38172028c209842504a20b4c5bc40a3817200ac0888d17271a0034325842503da104c32086390c8e07bc05182d31e6201740af82992ace335c199824b26e222544ac8ed30bd63cec44b85bf011229e469a8a6b004e3ad49e7415f8dce0cbc2bd40a38172044468b800d271a1b9c32581ed0c7207bc9ce851f02be33bc0f781ed273a3e64705802b03be0a3c14c8f491f161c3c14094a726e248aca8382df07263b9475f87a10145057e0f781ed273a02e4015811100ba057c4a8895312b24d8c44e8977112e08f4063808b01120a3c14c819103f214a41a884a30aea045c53e816286a33ea41a88e9282c7058c75b81651cf507e63da854c82bf192c68b863903de07b49ce851f01720444006815f0532192c68b863903f10d460b28f4482bf01740f781ed273a00ac0af83510d6220649cf93fd0a923d1240cc5290a56451c32584250c82106c31c864703de07ac1888d388d6348ac02e81ef03da4e7401586e703be1c3c14094a726e2541c16f83930f421edc22a91d30a52058c7788e0d014511567d48ebd1dc206541664351a45601740f781ed273a253444b808b01120a3c22a9371112a0d4477089951f6111560c881ed03d63adc0ca81af1daa3d4445d81871ebe16dc3818a7e86a301744a6889701121b9c387937106a214a4a8387b71a6e058a1a8d4a92361057e02e81ef03da4e740158f8702be0a3c7a08351111e25d40448455128e227c11e8e8f02ca3e4c2c1c7ad0a52153222ac19103de07b49ce8f8703d64f5425186ad0aea29fc53e85b71d76061c0ca8edc86a34d8c44e93d5047a1ab474793fd02ca14a47c9415f83de07b49ce8f87049207a40458ccb18e6299c447802726c6013412e84a31d76047466e40b98056044468b800d271a1b9c32581ed0c7207bc15482af02be223c446889126c64f444bb80b906664e7428f83f903de07b49ce89f9009a0d443d6854d0a523e2c7cc8ebf2a7a08fc7e343519f52058c7c9823f2a7a3fc2199c64b0c8218e43238f311e56017422a9371112a3b4c4ca8f3a8173057c4478111055e00ac68b800d271a1b9c14c833301720cbc1a8857ba93e3ce222acf23275e2b321a8c32f26c60aa4015864b03da190431c864703de4e7428f83f91f524f5435693e30a564d4c9cc40b9a6c60abc154864b03da07a431c81ef1e5e4e7428f8f9909164f5435a86e11f8e2f9475f8c7301720292199c1110532345c9c6864b03da18e40f7805d1e5e4e740fcc51f16c1057e08882af05524e340af805d00b601647a48f2f1dca27e49b8804d1f163afc14c81ad0001057e08882af00564e340458089051e0a640af8f491e5e3e2c9b8922b1dca) (ReplayFast.packedGroup 6 0x1aec03c8fbf1dde123429581a10112223c44693d1114a0562076c0910056028405b818f01da0bfc34a86bb091a3efa076c091005602847f194671f7e1234296805701be3efc26a80bd1036058416f895305ea513418480ed02963bbc03c83b304f9052e3208647029216fc0a585eb15aa21d234ac05701be190432381eb0a8e1c5417f88b90d760bd477785eb1f7e0c2429589950b7e256465d8ad5112e21fc0a58088831f015c06f895101de3f8c2a3871505fe22e435d82f51dde3efc4ca830881df254445380570a5a03bc16f86bb1f7e13540b040918056015c050853b0c9618e405b85231eaa091c0488eef031e0a44147828b1f223ddc79b922b0dda3b1c43781030d2a21d445382c101de14b47f146958916177e9988fa4831f3d5402b80a1016e27fc7f1818f0a8f14ec32586390a46135426d8fbf1f4a1bac2588013001a132e3df837e831f028402b8f5513fe3f8c0488eef00565214447888d26c64f4407593af05c23efc7bb802b0e261efca1b871f1f4a1b64a2140919eaa015c35c818f290a22349e893af1f7e132c3cd827507260242265c7050995063e26a84df1f7e13147f04091912225dc44693d10d2a015c29d81ed03d2190431c81eb275e3efc03d818f030a17642ef8fe1000e02447c881c51e261a8c76389cb03e6151a34ac8ad0142015c4ff8fe30a76190431c81eb0a5603a47df807b0e264dcc2ec8fe11e261a8c34a8b4e915b028402b89ff1fc622b4077852b1f7e01ec92b48ad80ae22b447e82730e0e1c147df84cb89963faa4ffc2ed0e0214b493846b99eaa037c212841b051e0a2c7bb8f370dda1ae44fdc86f05820c645ca486f85da055a35cc52d02af0b047f140eb848e22943cd827304e203ac35c815710dd27e630a84c292eb29c49c1497392e632cc1148c4a92e708d41158c2e922b07ac7898fbf1dde084c2958cbc922314ac2c148bf99164f5245dc1ef03d601d40804893969e08a4598487380d64d4a40cc35117ae201e42c8c1c86a3215c4358bdc86630cc43db83508f6b3dbc7eb86b71e991ec60ae88091de90d46212841b000201d4188835086631f0c198479f81d22caa38dc5430dab14b42958fc28d7701f438d43318f8a0cc2358cbd110b2301a2c1cb2b16fa02fc5f7457b96de2db44298b5c8a932d0c4298b548a87192c32086390c8e3a749cc85291d31128e5c7857b17410cc63db84250836000418a833100f201f417a84550946150c2a48b8f17420ca45b8875f0af7214c5cf45498c96190431c864703d60c8c5a18bdd01d21e1c9cc4543972a0c8c5e844a38c82191c2f58e8b1ede3dec76c8f6b1f0614b42df8bfe866310943db841b062a0004251825508aa0cc47458f6f1ef63cf429682ed17290cc614795491d0e3d641988f4c894710943db841b062a000432086390842191c0f5806d00e202740ea86a30bc61b9ca6583c709461524aa48b91172a2e642a184b91f6d152677f86991edd128e5a78b9b18022f146088c1d1556450222ac1eb1672192c2128641083618e4323831516c62d640748e8b1d3a4e64aa4852900fa3a621c0c4f91a1d0cce14c8f4084ab00040098e2704aa384c03a8413084a0ccc16c83811c7e383c1598b56870326f4ab3433380020954709807700ea01cc3738e231c4e109420d91471c860c4417194cb06650d9e17188bf0d6d0d460f580fc8667386c7118e330c82106c21086471c920f1c2f585bf073e351a198c52d1729095600082551c6601ec70d8e2700fa388c170841b01be1094187833284ab0d44000833100f2386c12a8e3b1c1e389c212841303d2106c0f58e1d04264f1458c831d064607cc59d8b431c2e0b4c1c0847e86a3037c212841b06a20c54a3d8001066201e470d81eb1c6e14ac5a482131c390d46000833100f2386c199c1eb1c3a084c59e433184aa38ec25b80df1c4e0004212841b1c460c3c03f82e11c1e07a40f58e1d163e2cf40f982291c2e071c57f425581be383c7138001002610940f4841b1c3a0cc403c8e23061e0b8412a8b1f2ace0a340f98e2b267e385a198c5ed096e190432381eb1c36178c10985bb16990cbe2988d5e84ab037c000826d083610941878e2705c21c1c70780a100aa30ac1b388fd0a5614c44ab8e371c860954a418e490e221ef4a678d570f6238fa12ac4cf2aea38ba0fcc1a30b7623ca0b1c03d0dca058c47141df8d8e1b24013413b8de2011409d40019a2e00020b1d35927a9000600691470001044635d88ec80030004212841b03de07ac38793e5050102e629484f50665028e77c82931e0500069a984250222003420d830f00025524005c72d100d0006088841b084a0c3c00080a30c96190431c864716b24e347a482871e6100060058111084a106c9a9830f00023954726852b27d9000620d842526a60c3c32580b90826028c169800b00020444006863903be07e428f816304aa0abc44942559e464c3474287070a560284170950e83f3106c212830f03da07bc0228a71004e1b544fd879f2a91077e0f681ef099a058c0228a71004e1b54a68954914d22a14157912082c73cb47498f45055e14ac1708d1082bf2f7c59380bf16f10306212841b151902e69a98413084a028c169800d0c9618e4249851f0016044420d830f017203041fc95488147002c0008111001a192c21281ed083618e40f78249273a)))) (q (q (ReplayFast.packedGroup 6 0xcbe320842508360c6432385e31dda39f476a8ee51de23bd42dc82ed065d1a562c28d5c810f0b4404345df965608a45a445838086031a2a3c7c50dce1daa16dd3c715ed077e0f681ef03bd03be32081490c8e17ac20d8425061e3dbc7458f6b1e7a3dec7c186d505da16fc6af40e38c9618e428f800100d601c47b78e8b1cae3d9c7b5852b01dd031e165954481234f9c79a40198dee4f62007c94305be031a006c0191fa60034009800f1f4a038c2a38f5501223a9403b806b00e63efc71f8eef09ae3f8414186eb0f3251f473684b31d8e3f9c2c1802b0aea040c0ca8f37051604963718369024902462a38f5501c6003c7d2800d002600647e984250826106c21080df01223bbc036807b1c7e3efc26b8fe105061e64a3e8ec71fce160c79b82db071e0da42d18f77061e0b84ab08d0c8b070a0c212841313a6168c16c4091812238fc0a485471eaa003c7d280191fa607a420d842103d603b404e8e6d1e26084c58c81f31d8e073c7c883bd07322d02048c5470292003406f808100fe003c7d280191fa602443868c3a8123037c2a38f55084a106c0f58f77061e0a3c17080911925151e00794fb1f49031e3cd8272801f07ac00780c71c7e134401884dd1f7e3f84654800d0046004c1848f551e6e0a2c006807b1dde008c00983091eaa175c78980070e0a273a264c28f05c206841cc87c127e209c20a5c6ed24a1031e24d800d002600647e9864b084a104c31c806b00de01c40368ea51eaa3efc77784cf1fc2052c4de80c70a4a0b640abc7c90ab1031e78981eb018e51fc7bb8f91051a4f120a5ceef1e26084c7aa841b084207ac79b947f1f220ef41448399192903de5908b73017e2ea2076c04b0a2a502a05dc425082607a40f780d501b2012416a400d80323f4c07b80bb1c7e4e347df81ef03d6052c00680ed1f4a1bac92887091fc614c407c8ea481db07ac076414b80323f4c05d8e3f271a0a0c7d281eb01da3efa07bc0191fa602ec71f938d1f7e07b40f780f700023ddc1418fa509a22ab46788aaf004e0a540248f3681ef00642d18fd281db134400740bb8c9618e4a81800d0f9233ac29285588033006473680ed009602ec04b80bb02ae03dc752814b1f7e14ac0768425083601bc7aa86eb13f502ee05d814ba92e03b205dc15701ee3a9471f80bb1e6e00bc0768fbf0a5613540a58f9109924f8c14594fb1ea9132637f87070e063f8c7aa8feb05fe0bd20a5ce3f1f7e135407b8ea50a56055c05d8f37005e07ac14b93e30dfe1c1c7f18f5505fe326c66880e10295055e05d80191cda14ec212841302ad0c260f681ef049601f401340ed8a7618e4325851d003239b40f481ef01da00fc06a40ed9c7e03b41848f9081db03dc7528fa501da3efc266806301763cdc372853b0c72192c28e80191cda07a40f782970f1e056c76382a9008e036a184cf1301ee3a940768fbf0a56190429d80bb1e6e18e435386991a02245414593711ea903b629d86390c9614747d280f71d4a02ec79b80191cda03b4a0582a9007e38fc26d805702b60a2ca338f5482b71b9401e8159a7d24f3207bc0bb1e6e0064736853b0c9618e40f781eb02b23ddc07682a9061201dc0ad80f71f4a147416f830505fa00f4372940b1fc63d5401f87011c7e0a2c02d879d27990c2605d8f3726a601ac71f80751eaa0a2c0ac8f7703d60c2418280fc86133efc383806926a601ac71f84d503d63f8c294945501f9056e00c8e6d009614ec0ac8f7701da07bc0f5807701ee29c419d943682b302ec00c8e6d0a761094209831b02af0b54076c64b03d218e40f780d901a6012c28e40c7809207a40f782c901a502ee07180bb1c7e13546548fbe817702ec00c8e6d0092104c21080711f7e13342698fa51fc21bb43cc947d04d251fc1c540bb803239b4024824903da07bc9ce8027092a3e942668fbe8123084c7894019816e0244752801901760c247aa40198032056471f853b0c9618e405b852309b6177a05dc1591c7e016c00c80911d4a02ec148828f1f221bb47bb922b1d8e031c03b80731f7e3bbc0ca82cd02ad031e00c922b1d8e1bb40ac8e3f005607b40f7939d1f4a13d478981f3034e02244479363113a08fc0638fe7055254f205dc0190492056471f80911d4a14ec3258639016e148c0f681e903de02ec9ce8fa509ea299c6398027009a03b478940bb8056016c045888d27a21e6c44782470c9618e405b852303d207ac03b80731f7e3bbc2468707093212fc0ae815b193231b405d8874861301d400682fd1175006679b83091f4a038c375849302b238fc29d864b0c7202dc29186410842191c26a84df0a8e12c49c58fbf1fc226dc00980190e1a13242ce93ba8613056471f802b01223a9426d8c7f28ba3ddc4a6936f112e3d5402d818f8516022a0acc09110e63a92048c0911c7e0564296852b1fc649747df41598a76192c31c80b70a46109420981e901de3e942c1933105b503be27a8bee81db07cc76340918a76192c31c80b70a46109420981e9012203b400082d900fa24447df40ed812200ac02b80a10a76192c31c80b70a4603b47c881591fc614b40779363113a063c9988fa5091613d426d8ab927aa030c06286e1014a0aa47f38be51d8d063e05b8425082607a416d8f37052e33fc63a80bf199905660768f91012200ac05080b70a8e052e17f80572902) (ReplayFast.packedGroup 6 0x62a198d013050e4042184d115224e0a2c80a4255845208c459841df8de230f2077c529273d036e009938281831b9401e80da8007000c060807101de25d2001c003001a030412a86e70e1a206c0ef871c83df14ac5ca40ef802600fc00040e380d222e206dc23f06d215fa060c00d0dce0304a8380c1001a1b9c9e180c1001a1b9c0018087084a106c18880e301de004c02a80db00d60cc206dc003010e00340f481ef04aa390c71189c50d6e38bc18488f70a324e4406d82a905a23884199c03d0dca4f32077c0870006003437380c101c600044e280ef007e229418440ef801a030437380ee81c7109420d83111c4e3cf40718001007e03be538871c81c73dac7bd806b1d1614c41768cd08183000c043800d084a190420d84210c8e1f0c3db80e30e1e1c2c18880c100020954035806d0bd60f1c199954901de3b62199c1eb1926335466987b1199d0306071870f001a1edc3e18003010e2714060801303bd038e00687b70f86000c04380e3000227140ef803f0665030606083d11ed63dbc7bd8f3d1ece3a2c03484cd13810f46060842508360c4400083092a9200fc0f681ef14c6299401343339c6638dc7218e2f0a52133467840e3801a004c0ef80e2861338cc71b8e431c5e388c266905083bf07a40f780d30ec20352071c00d0f6e106c32587c30006109431c825500d601bc187948d01c6147caa48b911726150c5ca853d1fad000e043800d03da07bc19983d100060c24125870f224a077c3e188a70926009c03a845483bf00340ef8309801a451c006833307a2000c38d86b906120b8c36a471b9e92134426a8f4514123d3236ac00d06660f440018309084a106c18886d50a8707ac07e8b950e36150c2988fb68dab091400643099f86134426a8fa914123f5a001c333010e0034212841b092a0c24001800100ee0c3c3da87db08a9000e00180552719000ea34800d092a0ccc184842508360c3c3da849506660c2400689c5000651c44394003810e003400180310daa3d147ce8e9313fe3ea2439c49506660c2435c95490836109418783d1001a271404384210fb634cc69f8d250f2e175c1e3887309b63a4c7708fb10a5a0e7c6a248739dd2066c78747db90de00323dac70d29ad1b56017803103d207bc5048d151e5a146436a46d980ea502235ec02328011ae600683330d723dac35e84d109aa296a35cc6d90f6a01dc745849506660c2479e805b0e1a021c00691471ef61ae472b80a113fe1f6a35cc70d29761ae47b346d98f6a01dc745849506660c2479e805b010e00348a38f7b287a395c36c943e8f6b0034386800129763d9c35e86b98dce136c5394333801a004c000804b06663d9c35c84d109b63dac4378f6e8d73004c000804706663ae40248f2700963d9c01480870f6a3dac43986b91ec6160445d8f7300b2131476c487386661ed47b580130052021c0068f3d10e63deca1f937e90e71c3489247b58026000402383331d720124793804b1ece00a4006808700ba22ec7b186b9228e3cf47bd80c113823a2a35cc8950d710cce009842508360ccc38787b5115a21ca45dc891035a516447848ad802600040f594088f6b0ccc387912500190cce3da881b001a021c8a380130002012c7a28f4909a200a47ac80c10dfe0ccc74347b59036003404388ad114a451c3da48b98e0e49623dac26d0052004c06087b51d323a748288ea88f6b016c136808b111a1e6c9e886b70f6a4ebc7e148a58026229400048ad8026000402588a5114f229c26884db1f6d229e7cc84d51f3922963e185190ab11e3e372878e91231b9493a487f90fe2c0408b8b2090ff047408c8af690e70c54140486f8e1a0e6a40dc01327191e7629593e28e0b4d8c98180da8db307a40f78029006200bc7b38f270a361b5616880da87a3021c5af43338a624f8a198d54916b10bd62899330810f00341e886d50e1e106c2098485010e0bd42a3825506660cc439243338db20ccc79e46d9851e0a447b146d58dce1c8a2a3c0490db10bd637380870c82191c2a3870f0daa389c71082931c564dc470d871f228e1f0c72182f51c6e3924425880b1c6617ac38246d5810e151c36a8f2719ae1c3c9b886e70e3e451c3e182f51e723cec425880b1e76001479c8ed30c96190431c86470bd63cc4382c5bf0a5237ca36ac297052a3d8c8a386b905eb109420d82f529d2225235ccf8324c620747bf4547aace3cf4793828b1c4d0f463c4800c86fb0144063432f8dce1f141be854683bf1c3ca6d40878f12021c1978425083607ac35c81df00d601bc18783d11dba3d8c7478f4104260b8459e43d183be0cbc210841b0d7201bc1de806b010e104c23f86d50e0a07ac1098b4307a22d02382ce87051a3a2a36cc6f305a2099a35cc06d03bf000401f81df14e21c8a051c70f132d021e35c8efb0e1e265c35c8efb00de0cbc77f8001010e028a35cc32f1e060a3414486b88dab3b5414682891db2160c76946b99df2160c77f432f865e025c01f878900010cbe04e81c903aa01ac03780710c82191c2f18425083610840f586e7228e532c18c83c7065e1ae477d8f5f1d0e3d247ac8531234d1ae635c8e991f963f0c7dd82ed073e16f46a346b98c82192c31c864703d61ae47f98f1727320e7c2df821319551ae60f586a31d423ab42dd839f1a8e36743c38da08d470bb429891191949)) (q (ReplayFast.packedGroup 6 0x8cc58243d387ca0f4c5ad4e699cd22dc41948b589cdf0f545814e6d87b62ee2519c01d1465275e3a2843913ad39a618f832316ad398e18e8b76828b007c00981449cbf1a0c0ae82189cb7365c1b74e598792120a290c8732a6650cc29040878c7255740434d578fd2355a6fec60102a2335c22a4d85a86635d410343ab88520eac18747f3aa360daa37bc6f70fe5360e6c18dfd1b09360e3f38d82917700c445d48eb811a23ac9e64e57819a04b41034ccd80d6333407c4d01802a340272ac015002603e2729c0430125394687a953306b5357e22c8d5e9a1f116c4048d0f282a52e2727c4330cb64ad2726cdcb11d138ce339812d1c6539261a683cb0d12117c404815d297253d410c4a758d1e29d2721c45b1a1d360e3f28d829c7f556c2414e3ba1ea54cc4204e37a17e50cc8e84e33819e0822717c04b283520fe3a788db124e200c41f4e2b853610c443c4aad8882506241fc34d079a2ab221ac435107d389e36694509c47246c1b74e21802a00940a14e1b921654840a14e178de61d9a6abc4331aae36721d2c3cd074937f63f48dfc94c718045314d458ebe35144204e13869a0db2703c45b1a1e20240aa94169acf0af440a4d61804a0352168c44d05a1343e3408d0e960302bc16c4ad596022b546b44d57823a355a580cb011ace1ddc6b04b018ef22c02701d3b31c0e21547014c938bda324a707c75d06b5102eaa5840a9c1b104436c4e0b8faa204a702c11d1c031fa41b74dfb8e1a1b5a56acad51c09326e2358c9a9bef1f54a6f88129beb110c2414cd399a6233a6f9c2d51bc701246dbc6ed04d136d602182689b43246c1b64d9f8e1e295a6cec4330cb604740fe493d88b224f208fc051023d3606467891d06d5357e0ae8683074a53d410a4d5d867a500a6adc6e90fe5355e9aa836e9a8b0b6416a8d3f8092499269cc4491916120a69bc5d523dd31ce69b8c731b4534de40188051c0134d6232833d26d934ce2248846959b349c56680d69a63004c09f46d9862a1b641884d27803a004c06b4d258d12118410a4d1f887a549a68cc43d1a2f0fbc2414d1588ca554a688ce47107a3902126c0790625092e126824b06211da637987689a1f20244264d0d82fa05dc0134357906e0d5a38ac715294d19ae335939a9a03004c07d4ccd802a024a506ca0d199933fe3048dfa8fbf1f7c4384a0d909e2832678c7d50e4e1fc266ec5710c99335e46d8cd3918e06ea667c76d23e1289e1a98a26999b36d442c8e069997043c4854c758d0617d463a4cbd8d0a356a4f3c9e710992a0e54182ba830b01cc0c24cbb8d1e089a659c4672aa532ae279891485e7117c3bc82f2994b119c98c4c9b8d1e06041134c998ef629a264ac8050ac617cc0ae85c4992705240dd4c9192f6162a25ac8050ac61a0c25a4c8fa1320702643c65b190d322e485838526391d6e4d1803f0eb5321e08b81fc87130b241c4417182e250a263fc1171bc52ae6222825d157131b663688da98f710ec9964c758ac612d2639c8011b3d31b646381be9897088c0399318987b024c4d18041040d30be7b28f3f052238a2615c9af0e952f965f28297052247325f2d03b051240e2580c7871be92b563bd8df6959b005c0c54abb80de529a3adc01d01a9097e3ad825e957303341694aaf8bea4cca556c14f074926ae4d989aa8e9f1a249dc474d8e324d2c13e80790bcd1abe3a786af0e990bbe06f82ee908f1d744234aab839a088a54ed4670bcd2a36318950082cf05ac0b34a8783da0d549974a7381ea29ca542c0b10a452a0e48188d094ff0974a064a7da83a004ca0d4a3da63202a451e4a7b80f20a0253cc129026a009a53ac17f0445298e0aa81ba883f107c208842514c529ce079802694e3088c99c818a94d70d540134a69842e1174a9c4a678622295c18a4a6585460c62008d30900225042531d343235210a252dc0491379225603a889494af01d4a534a45a8224c24023941a86af0d5c2144a3d84464c6403980fa946700940c5437386e610a236ac66f0da9289e2358428941b21846db48bd809222f245cc447117124f60ae86830429241649e890493ff111c984425f888a0cec12f829f05a91e463c887930dad15de14a857693f700e4a2d49d3899a474a3edc6710fb51e5e1478796939f01844ff44c980b61322313c1e92a6d0c5e3138316939710dc8ea49c180b629124dbc4d71465265e3289524932b0184a1e4975805a31ea4b4c44d2981257e2199488859b13541664949806a51724a0c03d129120ce01d9150875b042c1d641e580c230aa082c1e502091f4e419895e83cf20cc3e940a783ce029a274c48f09d11ec621b87b083ff10ec0ff4915807a51b22d4c0690b51244626e94c2847f00ec11f48b98cde50b22ebc4950bad22b623393448f1714c43d386ff05ca1cac3c548a783d225a2452c1eb12810de6220820a84d71bcc135410986f20422439c05113a5206e22194448fb720d4289850727de4d923dac46705791ec632f951888f3197c23c95188ecb1a3430b86a48e375044a9080d68dab4c24a0880a902551ae632c8117087607f22bfc6650aa61a822a1c44b29ed12d69db821488ab1a0c0a882148753139c32b862e83ff19840ff42d18eca211a135c04905a209aa1d3c3a9080e0e9a084c109096910869b193911fdd106e01e86e522c90f4603681070386) (q (ReplayFast.packedGroup 6 0x18dc3b48f230a4911fe32486370a3e151c28e43bd877a38d47dc84df1f790ef61de8e3909a638f21dec4d509ae3f421cec6490c6e0e74439851f0f8614921cec4270c92105431b87610a461f2416c425584aa224c5884227882a18fc20e86370492089c984930b2822229c0658d8504ce04a43638027189608ec5888bd7045e2d3a113ce6916222f5c11a8b3083a3010c6db841d267601ac31f806d044e01bc7c384270846191474481d1073a0df437694cb05820f1c2f58319077a133474f8f4f1dd61a8c7ec43bd884e107418c863f044e3d1c74b8ee30d463eaa1bec37d26610e763768f8703a2160c7e0933b00de3d2c0358e9b1d123ee402186490c6e099c15482c90a46398499884f701423e6c01b94cb058203147e68fc511360bb43d2872b13661bf20e8cf871d120e74797841d084e4cec035806f061e18fc0368227004620e441b84150c6e20d42118249013a07540e886ed08fe0e2c99586d70fe21c2430b82331a863bf47418eaf1da10e76744841508464dac04e81331dae0e747b884d31eea0754746439da67601bc744849b0df2124c04e8ed7077a4dac035806d1db60e721decf4f09a63d4c0ea8e90873b027420e8427061e18fc11384231cfe3a7c2698ea303aa532c3098709077a0e7276dced726763a24249841d084e01ac037830f05c207bc5ca85310e123f6276bcf8726763a24249841d084e01ac037830f1f723a6c7a58f6d05c22e54384852d1f893a26744809c9d5f107431f8227107220dc211864504921bb436b870b0e120f1c2f586a31e313a2620e933b00d601b403780231f0e20e42138837084609247448e9b1e963b9c37685a30dae0c3c7b6870b05c20f1c7e6839f17193a4620a84231ea63d1c0e88e8da8c60e2a744c5a326761074035863f00da089c0378f87084e108c322830f1f161c2c38483c70bd63e446a38f7d1d1a3cfc3518eda9a8f107421183c70c7e089c1ce8ed71de63b7c73f82e10a620a34668439d873a3a247488f931d5d0e767cc8f431ec23d6c2df839d05ca351a7ccc6a31f2a3fd47c9c28d0b7e33a27c8c41d0c7e089c31b922b03aa0fd44ff86a504663bf47418f190d463b427c5d33b004620e441b82490dda1b5a797cf2f1f163ef42668fd09f1713642678fb89e5f3e6c7cf84d31f450df6324863706fa3cbc29148ff91fe09da7c3c2490dda12527c1d3df09753dfe026947691f70144213841511f51bde41b883507061bda47dc8fb14120b627bdc7a706cd37ee4118fcc892b20e441b84951bf51da63e387689eef041c0e3818a80430084a694f7389f24f523b4c839106a0b2c3b44d499a8e20046a44d43882a10742408423077a350c7c64f6f9c963f342688fb29ed738947a584d11e8d3d9e7b38e3d1f7a13447d14f679ece38c426b8f9a9ecf133c26e8e349a87109c20e83111eda3d2c7738fc507320b8c2398d42846708cc5a78bd704562cc27b1c6c11021124e41c88370492124c37c86d6917f13cc36e88bf0aa13d7e22188429eb30ac49e64f55856243627a8c06f26753d3634f85d29e931bd477a47438e86307c3a28bf68e871d0c3a08bf893cf110410342658dda0b2c132474b8f4a1cac15a874a91bf1a2422f82170f0e237c4f34f45822e334c6434f41887e0cfc2424f3d8ec21f2a79dc68d08ce088a79cc0310dba459212dc0390dc6096a475c2b1052a23aa69fc3831a7d3cde036804129f93cc69c8878c8bbb177438b48f983ca08f444f88f89e5714ac2a6402b80563caa0c7c02f031d3cbe16488729e5b016c795c28f01153c8e1648a5a9e2f16dc789c70727f53c3e27c80372ad2252a783d1d123c20a2c81f4f03800a421414b92c281a7034ca814eff8082434a698c01f1a613bee330843b28e925be4b7869a9df3110c42046fd8dfa52aa53ac46714e93bd63318611262d31ee63d94c504293bc64af94c508a93bbe22188469d4316747504eed8e1a130a774c857166d3b960749492993303a464c4ee1886607f276ec075274d3b6623082189dab20042e44c958d0632524dbc02f136d397e22c8e5e9da71104a114ecb8cc61d92212c42500061cec20982d8814b122c0524e8f8d0a531a2fbc07321ed03ae01e85f680bf017c07549e988b627a2674c14919d111e621b84789d173a2c894913d05c644aa745ce8f1d1649f2660c40d078119ee33d867d0cf23302763c67b0cfa2d52069c01d0026034a761cb6d109e2dba75fc04b09613af66939410871b0e342d94ebb804a005c06b4a7f888a0b5453f82d8909319d44244eb9887a500a12ac69104a9289e0f58a269d6f29e4984473585c61cd275ac67526a202a438d47358e021cd2752cea5095d3ab640291c484ab095457c82371631095612a822d15ed3aa65aa8231162d3a9622381350096081a750c6710a393a7674e8b3a871b4cc41c64e9d96321ec45a34e998de212b2749c417081a0e3a1aac355071d39f605d800098cb182c6324e7391ae0852632c5f90c0631921bdc04324950dce1bd83729cd3547c59282371609398e73e8b4284731bb4a654233a97a08e41198b18998f39a46634a6ba68629ac2144cc7971e398c7398cc69d1f0b94170928a9d170bb49584e878d9a1b043f84e85967a2d0c1918b389cfb2cec18f8b3c9cf7438c15a923e9cef115ca5c4e73863a2d7211dc3e5046208ec5a143e595f2) (ReplayFast.packedGroup 6 0x3e1c7cd848b0dba1bb41de922b0dee3b042d98fc9047e16144a184810a9a1b5a240c6fb0e121c2c3878fc51f9a3d2c39587cf048e21c21dec6ed00463e34a658dfa873b073c04e426980463e1c1228fc083df31f47e24067851e016c9b08f2c806f008c7c38fb8804700dc1ce81ef08fe1bb401185231ee2019c37b8f8f051a52bc7a7406783de00dc0e8847f0dda008c0b68fd90a463dc42a38e6515423a7c7ee80670a3a225440e8fde80cf00dc0f78fdd08fe1bb4011816d1fb2148c7b88067073a0744213841d0c6e19147a7831105c60a347c7922b1d8a16cc2c28d5280471bb401b8067073a07bc23f81d11072109c41b841d0c6e19141248fd509023f6437f872b00461b5c385870f1fbe3d3c1348e6514b6378c1648f7106220b8c147828d1c723e3c133848924563a7c7ee8ec50b6614c434a4269848e1b74246851f12864f4443887fd1e25008e01b81ef1faa12047ec872b00ce1b74376847f03a2006c4de82a9004622f473284f90a3e2b4455f89470eee30aa011c01b137a00dc0f78fd509023f6439586ff00ce1b741ce847f091a074421384150c6e20d432282d900463e3c9158d3f1d8a16cc7ee8585047e2ba44f683bc80473dc4376801b04d2008c213841d05320a3471c8f4f04ce0c549d34481806e07bc7ea86ed1072109c41b8415083a20d412487090dae006c4de85250f7e3dc416c854f1f1e12042398aa5109e2a9a2a7c03700ce07bc31b88350c8a48ac69f8ec50b663f742c2854d907a2ba2292c83918f900de033839d03de11fc41c8837049200dc37687090d7a1b5c00d89bd04d205b43ca8427082a20d43df82d90a4a13cc1bd45258f7e006c31b8f790a4a05947ab828f1c82268c995940c8a4b20d4753852b0a9905b641c88350f6e1d9a01bc06703de11fc0e8816d006e3f942a38e7109ea20d46e3884f1b910dee568884f159500de01b816d00ce0dec72280310f42074445f86991e310dee03384f302da07bc23f81d11b7e14ac1bd8eaa84cf01ac0218637281a4cac729403782da07bc033839d08fe07441338fe509e600dc7be87b31b8900de37682671fca13cc36e81d1106a22f473880370a3e251c4a6889f112e1494722805d0112153c755936f1eb60a447ca922b1d9a069c78c454f8a5602846f58ded0e820312292c6ed117a39c4324863f0c6e19143fa82a906f608f49cc4267907220d470b416d8a52074441a8dcf109e3742033c1ef08fe074441c8837106a09247cf86ed00ce3e9c3b387b71f5614a42a686d70e163ecc4258dd080cf07bc7cf883900ce1e843d28c7d1f55019e0f78f9f04ce3eac29482671f561bfc0f785251f3e11fc0e88dbf0a9e13dc4dc8e5d12ae02a49cf93fd1e8e015402e80670e1e295c7188ee31ca605b407c42678a4a1cec37681ef1f3e11fc41c8427106e105412487090dae006c13386131cba0b6427b87bf158d184e3768249106e20e438486d7003609a413381651e8e1af41ce81ef08fe109c31b88bd1ed20a3c7188e53265629fa2a7c6ed03de3e7c23f81d1049236fc27b8e5d117a3da42a786fb0e121c3c7d58f470e5653622a7c839106e20d436b854d95ba213c57045258dda07bc7cf81d104923a5c295854f12a625dc2a685251ed222f472e454f80c620dc9fe84bb0df61c0c2db88111f6515362958839106e20d44bb898f0a9e1e2c7d587090dae2b744288ae08a4b13dc2a64523907220d437982cb0edd0e760e888350739147e01b8f728a3b209c7c743d1872616dc1e8449b90ba21546854423809a1dd21dec7df1285089e148940483df07bc11381d1106a0e7404093f30e1e1c2c1de8c2f1f0a207437b8f80877b1c2c387828f05323d847a1881d0dee3d721ceccfd109e33ea113c7c9093615620f7c245044e07bc72042278dda12dc41c8427106e18fc20e84230c8a010c6db93b106f6027404b806d0e4a3d4418c86bd0f921c2c2f583c71f22351c7c288231ec907be3928e310dba1bb40e887c90f7a38a47228f0f1c22378c0f794cb1c9507be7188637106a1914425839d24560e0c2d98e191c8e34442c28dfe83a33e1c0e886ed03de4cc4a658f6f044e207472386f7073b208c716422783a207bc99882271f0e1bb4a658f6f09a20e7440e8fae873b07440f79331044e3e1c1ce86ed2762532c7b78415083a1c9437b87c90902148a1cec39d09aa13447cf439d9c721334718422783a207bc9988f870dda532c7b78839106e20d41248e351f36136c7dc93b11f8a212c113870f0dae514c1b18af51f9220f47e0422783a207bc9988f870dda532c7b78e351f36136c7dc93b11f8a212c7b585a31f8a109c20e83111eda0a3ca7741ef83a23e1c213863f083a089c439849326d60aa438787090e4a0e743b082c905060c441de8a3d0b3e03f40f7851d1e9507be213841d0622147c71c8e451c52389470a82e303dd147e26a8ec51e9e3f647b88f11005a069c3cb42278dda07447c38415083a11fca658f6f09364ec428f82271f8a3db4242884b08ee2f72113c47f044e154c392422783a23e1c7b3847f083a105424d84850a3e1bb49d894cb1ede18dc113852526164cac6c245258c7e10741198aab0a4639147148e2d109611cc5ee452389a23eac7b48f89109611cc14c8cec8a3f3c3470f84d11e11147671a8fc51eda3f0402d87a7051e0d9a24dc47f0c92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x328e01a8ca32799387e39d92828c8303a43bd8541227518e631c86409b9337248638dc59b8a42ec15890bc896b057425a4e0f8292170a338c6711c1d38663048f44841f19d41074e178f0e03a49894e15a1ba401414590d08ed71dac70a927f051641a2368c6c90da21c8a70ac295050e416a708c7c70d5106ae0d4901e831b06340d581b5036e40920c6c18d20e606a4813418d831a069c8ba4dff9bfe38440cd81a7229938466ff9027032640ca6ffc1ab036a067c80f4dfb90120e926f6c7dd06dd37ae333857f0aa61d74a80459b8b36458492f4de38cce12026e8c1e9106a113c9a14dc99b8a476c15791f09b8b0ad415991ce874b0d341d24dbf8a8252c26c2cc1d10062f123a1c74316f62e1439f8b8684970c54125881681ab007400980d493db119c3468c4b1e7622b40f588350886206c9b6848321ae27b26b3c15d079e201422c9324896b17cc25a4d5f905e19644574d4789fa18b42c44d4388da4d12688c46d19f9343610991349a171104334899926123cec61788ac8bdf17bc2b1869b2356162a452c68d114933f634693450b66088a67dc6670d49335e66b821499b311244214cc59dca085a3e7c65b023a1f3a63ac15118e9323e26d8ae098fb0a3c35b4c378062136c02d957298670acc0624c2f8152011c2d94c2ba6321034a084be58cce1a342279309133254849a28223015216ca396c71126ca1cb40a34a7980ee4e12397c68b24dd19f633e8e730d3517a639780ad09d516ce2d985e888ff16cc23f4a758b6629d2539c5b31d6d29ae2d98a6a93a316cc53c49cf8b6634320b3c5b302cd205e2d98a72883f16cc20f45438b66150a3a9c5b30ea51e462d9879082ff16cc0bf46f98b66545a095c5b302551b5e2d99406828f16cc0a3450d8b661b5a013c5b3004d108e26d8caa82670b3ca0d411fa7061b2c2754023a71a004c30f40198046190c998936b023e0064211932302660e0c40b44238df2525c90780192086108c9988507241a137c5834423835e06e48aa842323ed0066998864b00a2006c394912323c6006404b801b0c961ca489191e30a1a4304283920d00d6442405089cf245e484a011d36b0b3a1be4a4b94cb242a207490b4019a662141c286864300a24dac37c8023292e410c14891f72456006440b4023812e0154036802300e201ac146920d2182465c88491eb0732028416089d12425008e03891f70912008a57ac04d05090246048918a8843011425741c3820e070c020842095d301bca894abb8e1e2aea570c94927ce521a0c7c05b031d2b761438cc495a32284a518d7c959715a430885aa83f7045c0fd49d9887602fc4ec42b984a60ae2563cac7232640fc0ca9152958f4f248128193205d0f765638c3707ba30ca563c3e307d2336255fc01728912aae2df920e954f264430d48bb852e22ea552caab28450bb68f2922705da4442550c4671e8129a62318f4094b710dc64349f588c211524f6c3ad085126fe71f84868e63110439849b98dba3c3a4c7c2cf0685254e4c38aae926311d423b9296862f158c08b8317126523ee21e941891df4c742d0890a91d7006c213841506720b5246bc15121f522f60d6914c914f321c08b8c8e9127224c10b48958eba4a0a449c8d70d3521061db8486907304540dd48118cb61ff63f493348e3719d42279283108e1c6a3f8c44d0ebe21023efc44d29391c6e3af871a8f9f3674a70858a8f67181c04281c08f4f0a6c0748a688f2b19b43bac75f2aa9083e227820e871710f41c5476f869a0f3c4028d5e8ed74914919828f20a91da61378803250248d414a905c87170d4c1f7838a8ecf2f9478346418c821a923a0c48105e11c0e19c93568dfb0dec8cd45238a464a9237bc68b0bc51b5623388ee8d9f4a9c91d82b521c11b1e239847523d51a8e34686958cd21a92324d29508ee47da322c6df1eb1184e333943a8bef0ac419945bd855e43ba2d9c6cf0d8e1c8a2d7c801000d153e19d924e8a9b11b411144a98b0a12a2292c6df11d5148e95985bf23690ebe1d789308a3f1b04365876a877301bc1dc415980ba00bc0ac451d80b600ac9f3837c89271104a9344818d1a1a9223fc4410da90ef69908d6682c713d40b1437d8dba147a1bdc37b232e16f490b437b8b7616e48cf42678b5a53c42d74227899a50bc65541ef8f4a1cac4df41d18dd60b0201bc6671ebd006e00d849310e600dc47d870926623cf4392416d8b6e17da01bc01b0b460df2011c423102d006e7c381ef00463e6c01880370a7611fc0e882490dda05b47e086dd09e64f544a389af00360aa4113837b1f89089e3d294ec8037008c7cd803702da3f0427981ef0062074436e93d512861e6c376848b107220dc1248ca7137a006c36b870b0e1e12047e68f4b1f92089c1c18f8c83df00dc29d847f00460744213841504921bb47c38f9b1c6a010c3fa8db703de05b47e082d909e60dec7e28dbf04ce0ef21bdc839106e1c2436b883506f505b60118f871f361bb401b853b08fe074441c8837106a09242a3816d1cc23f1427a837b0dae1c2c4fa8fcc83df008c7c38e350fea0aa47cd86ed006e14ec23f81d11072092429188bd1f82398436e84f30a3e251c4d7851d0f421e940f7451d907220dca768fc50e121efc56386d6877b14b474d426983aa026201bc03704d2008c0e88839106e18dc41a86450492) (ReplayFast.packedGroup 6 0x1f2414193b106fe4334913921709ae12f2091d111243a137c07580bd80ae022444693d1275e02f48f29481244d00668ae9223035e00b4004911100ae00648cf807b00f2485c8f284d7020248744a793ae82031bac14193b1219a12f49134019a2ba488c0d7802d001202040a481d70102488c00c91df01ba479403f828b0e1a30e461d84df2439037688880570e1e01f461d921706f6487426b852b018f3e0c04440198026488c00c85e706f62c3a00ccf23018e12dc386861f18764dac00c93a28013457406e807300d601dc03a919f209a485c8f28195020600b409d91df020247d400492231cca135c10693df1e2500260098db706ba26f415480c7000e51f49b59331001248a42ba84ed244e1b6c3d1812329da26bc45a4101805a040c0ca805500260a3c9b58575291a36dc384835d244e048c45b86b681bb070c8ef805101ba488c9b593310b3204048fa8f1d1c7a47949c6921700d226f46db82a9245e489c0f2821b243a28247bd800683cb0a3414781e4843747d48f2922704364d3c23687250ec25024927421b85c614a46a88cd109aa0a340f2d04d04d24802080c0c71e4626f416387250f92397454280fa81bb3c8478e81c323be4e3490b8e3d23ca01448ae81e5209a00b40d784d701ba47d40638f23137a36dc00390cd05520b1c15f820d111e223444e93d11e260dec2d1921d059a13dc91380c5060a027c080821b14d5083602d808881bb070c8ef81e5209a3c7471e91e5051e45740d7802d00b607e447984d7233e16dc046888d0f3631f4913828f00b60234446879b09320e4c2d482df01ba087410d800b063601443cd85a905be26f46db84451b9628f458041e580a2492a0e1c1c303bf53ec8f241c3806a47d403381638b46487209dc05f209a0a2c01786eb002601cc03b919f242e07e4911879928fa12cc8ae92290aea0654081812481d74e3490b406780be41341458b5f0dd61354030c80b242d017e022924a80731ca482640358072413401a803f8e52485a01cc035242e00bc01c920b0e1a018426e922326f651a48cf911100be00fc86640618072482c372802f00b600d490b8577219a017ca349110807300bc02d82870072018488882e128f2223c44693910f36191413980070d5a271493c90cc80c300d490b84f11ce6489a01cc0612446137c01c921c80c300d490b86eb0e1a00bc143837526f645748cf8975032a223c3cb9391244e0dfc32287b7000d017e01a9217050e1b9402f86450666001c154806107f2019c913921d09b639ca033c03510de485a030c4ed0a3230dc90e405f85c2016c78e8f2111d223c43cd93cb0d6e09cca3c92270df6137426d9223243a1ef473084c30ba63d3428b8554807f00f4170828711c6028402f88e8807300d490b946922220a1c3948283209a433401782af007255d4913403980c21c041b388f90f4222c201ac28700d200d401c904d09aa134426b921d2416488c14190cd055e55d491386b71ef623dc003939103be234c9144039806a1c1c03482870072482c01e86e5099a133c90e922328fe480401f88f7272249e432283330f1a433400382a924521f0c28c851f263d00fe13981e524ce0b7c888919f00d6475c1e240398dd600d402284b30aea0a1c01f921d09a6488c1e2947f28c61e648cf92012452457401c8103032e049201fc6eb00d20a1c09d8283000e433412b88e90f361adc9d89226806b0c6c128803f209a00d490e8067241604ec141800705ae37145bc4067807e413425b8287041a070c16e9200807f1c1c034802f01d6487401f90cd0aee019c36f8e7305be001c005922681d700bc3838069050e4144913818f0e12223c44693910f361914139800705be535a01fc02f050e0a0c90586e5007e2234474894328f219149e689152222001c15484ed1ce100fe38380690f361adc139922705be1ef407f4035850e43e4888806b006a433401f938f11d2250c0758ceb241500d61439051244e1c1c0348163055e482c47284ed07a200d447488ed0f3626bc489897704e60cdc2a882df0016001c43286ae806b00d4384864511a6001c91487b7263d0f46384828702c6482c37594a88387070c8ae88910b0223a4478922327a24e54789841b0b6e15d40e5861c83871c1c03481c311ee254413a83d11e250836143820d28fe488c2f3837b19e908368cf826d041a4802739c18f27e231f2738c7c328361db4a9080d89cd313cc8268295195647d44a3936f12ee3cac8884e6580e601dc1bd4e61815a142c24b4e5d86764d02424c44f1091394e37486e706b5392e1f988148a2312c425985110a0e1644326402180620082120c03109ba0902723c0170026062a722d175032a41ca71fc6811da912d622c84b483f7196c0fd49d98cbe276257ac01b15e9204608e8810895300ec254402b80b600aa71ec01b28e5374600d91dc850b006c1424c7d80b631f2397c6110e5d2f966e88be49597198c5654e39838a3dfa71ac6e92855096e1b4825a9c631a2476c441f8832107a2f4c01b2245143e28785e89b6b1bb46da4e2d80363ca2538cc4b14e10eae23483aa814b00ec0524e298bfa3a3a566ca33159927a634089e899d309b46744a73888e29ca41fc459107d298e1ed8a62997b117c65e4577806a15da3c7c2970f1d109e45c8ea486e7006c1b9441f884e107a712c46326d9)) (q (ReplayFast.packedGroup 6 0x1b74a299229095208fc4fd84f909a2477c8669217009201f41424059807200bc8268009241600648ae803b1e3a01d40b29469244e485c268805d0112223c9b1823f2452016400385251372477c86680490509016637480550e1e0d8a02ad21d005e0154900904d00b247d414c805e80b300648ae8009241600bc826921d09b60154900878f23be00e401d936f1e4644448668057014213d4044888f26c622749ea80c30d6a029202ac02f209a4dc48cf80590012482c26d80390032457401d870f0112223c9b1823f00a900e6017904d003245740d6819524024dc48cf402f8012482c00c915d00761c3c78e85e923be4764866802f2222028401c921d09ea019c8fa91a5244e022c06282b5018d022e27a86e5114626c43a580c680cf4444866921d0012482c27a80a10dca0abc11e8ca3113e0a4c4a39201129251fc26c922280730e6c00382b50012482c27c803b047a228c478945304b648a2017d1d9219a00249058f1d0bd2477c372806f0e1e00648ae936f02ca47d4913802f243a0e6c00384f9129626c49ca9453095248a2017c2af0012482c3d680b901d5006600c85b7007200bc826403980ce4874004920b0062136c01c919f00b2022c8ef922b28be480491481a10dc20224447936327aa13cc27a80070a8e4332045c0092416019c90e84db0102022c14a91f526de444405e86bb242e028c00387af1cd1022e00c8067243a00e48cf80590012482c26d80310b6e022c8888165244e21f488e92168117002490586e509b600c4045815b111e2234154936327a2108c9ea800709da1b9c1fc922702c2018201cd37124021c3c53d8039012e019e080904d003216dc3878f1d07364474003921701ba477c915814b15ea48048fa80750532019c8884101803216dc017cae92342488c79b837a8033006491591df005e040406ec00924161b9438782450e4a001c3d087bd0f92489c8fa872b052a0ac42fb88ed135e1d2441e8055a8a648a2017c0092416006491591df243a037476e93a70d76444402a806f242e14ac82684d1097600bc4a8829526c647d421180c681bb006406e81018772413206ed21d0012482c00c922b23be1b9401e9371233e1c3c78e8f2100b2136c06e911126de295c18391f5075e0a542bb808b02b6433444782a90152011c101870481bb0024905921d09b64dc48cf80590dca00f405e91f5052a51e40ad888f05520ac49b1800727aa2d8c276852d07f2489a05ec0092416136c17f92270a5a02f4063c0a3000d02f62798cab0f4a446a04bd21d00bf002490584db16bd006638780092416480477f904d00be444400c921d09b6025c01c8b5e812f002490584db00ae00c435d8a7b242e467c29581a1018d006602f91111dfe4134900870f0736001c00c86bb242e025c14b829923be052c8fa409780ce168c8fa4019a40200e400c870f0736001c004920b0062134403391f505fe1f240a592270e42477c0b086e912a23cc491440678012482c268803128f2223c446939127a217dc0b091df0556489a02fceff209a4804387800924163c7403a936f02ca3b7457a91f5244e00e48ef805f243a51a41cd9217000e134402e86ff0bee4f4c25f405f82ca489c004920b0062136c43e801880733c7479082970532477c8fa804d137a36dc17d8377265d00be888904d00ba00249058031243a14ac7c1808a8013077c0048799244600bc8268039242e09b403487071e6e467c1bd806723ea017c0e89111244e0bb404e8531039e13049008959073223fa033c03900121e64911802f209a3cdc1bd85e7233e00d48ef922b24020a346744039807200be0048799005e477c915922324024e4c4149228805f019c90b946723ca00bc09d938c805f4444033921728ce479401a91f50e1a00bc61d921c805f0024033921728ce479401a91f5051600bc3cc922309be50fc265922680cf00bc00487992446135c033829505160a5c8fa91e524024dbc3879371222230ec8cf921d0346037405e406780121e6491184d700ba12dc017806723ca025c8cf837b03460234447888d27224f4479984bb0dfe489c0ac91110a56040490e4159a6de0c348fa800b0c8a001a04bc06723ca00243cc922326e2480404b93932451019e00487992446135c0278067243a0a0c50490cd000e1b7c15a815880cf00bc03341238dd6044602784b080cf1c1c03180672221025e371802f136e0d9414b923c80a3063c8ef4033a8fe4132016c6450562044200cd467242d00268ae801923ea002490b8729209a00b4a3391e5006a0a3c8ef8051271a4dac03d8575233e06540818975111e22cc49f8db6801300648fa80092222457404b921d0506433401981df0506433405086eb006a477c17a9331000e13b4619889b13664ec43c59226812f1baca3080090032444429594fb222247d491382e506262e5200cc00922221bac00c85a3243a025c826872911ca53ec1609463242e13b417692272452048c3c4800682471ea4395883d0db607bc4d58746812f00242d1921d2222525c90b852b09aa2f82031c4d50f39006600491110dd645749118019209a1ca402282c1242e489c24680630dfe14c4091828321a643348f2809700660284123806d233e0dec08192548247444439492170dd60b049138531243a134c5f04019a44600248ae802d035e006488886eb0246) (q (ReplayFast.packedGroup 6 0x482c2668707243a4ec4925922705da4444298827711ee26b4017828d23ea3c8c2c190cd000e13e436e87a329d900be00c800b209a4794900926b233e0e641e18ce68057003c900801923ca0024905803523ea008490b84cd02c50086004920b007a00648f2828900164134038870d098a544ca29919f22ba48a40cb81030b0a0492007c033001700648f280092416002c26884db242e48742d191f5006a32a48ef400b80324794004920b0056003c005915d0042477c376802f051e0b048fa402f8012482c00c91e50056002c8ae800f00b6024436e80308043016c372828b0121002e007802b0016480400c91e52456477c01a91f50f7e00bc0108031a28e001a017c6e90581008601a91f50516002490586e50bda016c0188f1d1e4248a42be8911048225044a1894d0322068c15482b50f3622048cf90cd04b2041c023835d027a050c1a18203040a0b7c18182f90b5609c4214856b0726093a007c02b0016480400c91e500b60024905800f000e1b7401c91f5005e008491586c90dd2477c914828b0afa244412089411286068c15a879b233e43346178054807300ac00592010032479402d800924160a3c01a809123be48ac8ae4021a44e003c003872b0012482c36e801923ca1c04015800b2402016c018824709163c6c78f802f2456477c1458021245215f448882411282250c4a681a30f3621c4440827304ea1f4412c82eb1c5624941d24021803247940059201005e48ac8ef828b244e003c003872b0012482c36e870100b6091c24580210d9a1f3438f88710f92250c211921c80430e146ad87f70aea169c01081912aaa0ffa017c01923ca00ac004920b001e001c36e915d2316016c01881af134d003e015800b240200648f2805b0012482c018800f05160a3c8ef91f5245609948ae8383035e48a44d3823e801f489c015800b240200648f2805b0012482c00791df245645740488f350dc22234914879b070631f413291f4801f00648f292270e0200ac005920100b6002490580311e3a3c8401a86e523ea02443e2915d001e487401790cd132a4444a3490d7242e07e48cf81c500760aa49e688e927a200e201dc07306860d2416f830108fa09cc21488fd075a255c78b402f8f8a0b3c02393ff0a320d0ca0d846514ca035a007c02b0032479402d800924161b94048915d006a47d43e2870115c24334167803b001e0d0a015c01923ca016c004920b0056477c01a828b23ea168c90e8ae1219a00bc91380511016485c29480e3044e0b7c00387c5131d014600c91e50e020a2c004920b0dca00c4123848b0dce1ba40039229084613cc3d2872b1286251c4a68871135e22043a387e304b100be00c91e50056477c01a94c923e900ae015919f0016480400c91e500b6002490580310dda48ac405915d242e065402891f5051e0234447888d26c61e6c11f8c7d2452489c69f9147219a1474003402ba44600648f284c5242e00ac01791df0dda01448fa8c7d28c2489a028c6ed0032479402d800924163c8c2d190cd243a0b0491385290f52274a017c01923ca131490b8707001648040e6805b0012482c01880350dca0a2c8fa84990b460e4c90e83fb15c2018c1ae90cd2222096405480731c9900ae00c91e511fa4f2c02888fd279623dc9b1801923ca488c26292170e0e0524005920100b600249058f1b1e3e48ac8ae823f094a48a436e8d3f125e001c86682cb005647d2005c01923ca016c004920b00623c6c78f8291005e477c02b800b11ee23f49b193cb12ae27040469223032206b40d0915d233e041c26280f1242e48a4789939f0dc219fc9ea94d309ce195c2bc895280af00bc8ef8009241600c400c91e509a2137426d92172446487438684c528d2052c02b919e801700648f2829100b6002490580312ae2002a01cc16d1e25002e01c9217001651c48cf400b8072485c01791df00324794148805b0012482c018839924ce09c438082df244e002c003837d219a3c8ca348057a3ea1324888403980324794148805b0012482c01893e1003247941488499072a16a416f8993005e477c789939f0072001c005922718fa1e1c3bd91f50f8a342201cc67f00b600249058031048e3c6c78f86dd1e724f542b1865709ce00e449b888f26be27042e2403989ce19fc8cf82490012482c2458f1b1e3e158c24f8657126e4d7c2e2883322ba015c0268875013e03942d99110805f00648f2829100b6002490580311e363c7c372802f1176457401c888f111a4d8c9c8879b27a2245420d833304b21e3432b82a906be0d8401d921d00b251a490b85a909323c4c9cf829b072e158c33f84e71271016691486e905520024905891509da106c9e8879b00324794372824709163c6c78f911100aa023c003837d055a1cf48668d27271a485c38385a91e2621c417485631276079a02bc567020a0ea202ad1e5244e0bb4508403b8012482c48a84ed0032479401a91f500b600c45708423219a001c02383f90266489ca1f9110807300648f2805b0012482c017829111e900be00c91e5006a47d4004920b09a2136c90b921d0e1a1f2498f88272451006602a85a3007200bc8268009241600648ae803b23ea0164888805700ba253444b87c101120a5426891df1952485a02ed1f500aa0174122800680bb00bc82680592222015c01c801922ba1c3c004920b1e3a) (ReplayFast.packedGroup 6 0x20043408491091a2ad45738a5f0bfa11842e0898d10aa238457785530d52185c51681c3845211520b3c147100207bc0f081631e7605240e1866102ce07d44f68a1c83eb19842338f3b09160ef400481f703ea185c0e38ae7158242d48be851b1035059e32788ad01be1a34248848f281e33ec29d8ab51c522b6a0a3c1ef02c62b0c5718665028e29643b2816303de2b0c571816304a22a7c0a3827514b1051e0b1814710aa0064575414782c6094454f86171452059c3308aed1dde051a0b3c22908c21a240f088310922123c317816711aa053c4af8a97152209962318d1883df078432f829104ca0a3421f81ef052e058c0f0865f05220994146843f03de2b8c331868d04ee1a9214bc1631566197c0f08831092212342478a590d1222bc56b896d0a7a14d429980df01d21dcc2828a8883df0a440b18289038617f4300814914463cec17881ef12aa2a52146c16314ee0a34536429182c6094454d8a9f051b17f414442658cbe07840b18265051a1a3479d8cfb029209cc0e1c8310922123c340898703850a3605f865f03c220c4248848f051a1a04144862f0bfa235417887b0851b197c0f0883102c6122c248848f15662964344893512ce2b5c29e84fc84cb197c0f0883102c6124424785ed04ee0a245718a590c2e1a24514862f04520992144c831092212342478681100226d213bc5ed0cbe078479d814904ee079e418868103cd09de0b18ae30c2e09d64f68273909e2bb2136c7e513b108762318d1682c709b413a865f03c2058c30a86110bda122c248848f141e27bc139811713e616241148979130223546438405043a287a13ac26d02c6185430885ed091612445038a0f13de196c08b85891302235413989f304521ae452d8a1d05a227da139c1630c22283c136861513de045c0f882570916123479d94e70bb2176c0bc8a01143e200c96993f7230109c65238545147d09b6138826d0a761a2c9838a0684e309b429d868b1b3209b451c853d147d09b6136897f12ba058c2f6848b091a1384502426d93e2058c3088a0f04ae19a488f810f02c617b424584910b12041432c87dd006e2872134c66500431a2c010414b891612440a5415b8d0e056a12dc48b0922123c32e825a84cb23543d841638d161a540b18a1e84af094450141638d1609440b18cfb109e2a8a0b1c8310d16095c0b1848b092212342478a07140a27c4505853d19f607843428a1d01e224d44b689670a6613ec27e87870e761d1405b89fd0e0627da12dc73f25c509660f08a3e82c30584524865f1591095e345824884a3216450f41e7892212340f3424f8dea26a2124c6650d49091e2a28a1a848b2bb42ff8ab48483012c4d2423f89864e143608013096108f62588aca8173112c42280c92612033405c422781e20cd210ec6891265086e3428ad683df0e4c0f7420d895a3a6437a835a840b19a4225884501824c220fcc7e90f9d07be40a88090011079e07889850b8507964bc858683bf199c35341d1930625e20e1c491091a20042e5418f90aa2b620bfc9bb09f9059634181e30922123c2fa8d5f02c905b6248848d1012172a0b3c1e30922123c31788e1042905964c2813282c7193c35241618cc2197451d415b891a123c2998a1b0eee287a09dc6590275056624580370fba041408792ff14763bbc523414b8fca19642c3414790aa2baa09dc48b0922123c41787e5263624da099c491091a05442e1412b8fba00da092c43d27f104162c686250b1d040e506886b141a040642f88571b7903c62478491115d03be312862310021702075c75500b103961ea83db079e310a071c0471ac204fa06ec68d011a088a063c44f1d69031622594108187030c0628c25023a3142062c11502323222061cc83188a045c6bb40c18da230ba05ec6d10e5902e63688d10814b1b4467e40a38da2342a050c6d10b65027e368847e81331b4453a40978da21252048c6d114e5023e36889d0811b1b444e7408b8da2059a044c6d1102d01f6368875280cf1b443c840658da205fa031c6d10df10186368812a80bf1b442a1405d8da2051a02cc6d10a19009e368802680af18644214055979e2ca41158b4680a318c411140438f0e1e9a01fc21315f100f6198828f052a444a01dc68d1b3100e6334842a806b1f14941403384a60dc2018c4490fed00be14d82f28057200c00440218aa61a9a00cc5530d51003e693941e80170e0c135400980164134004915d073a00bc8ef801923ca4804144800922ba00ac005904d1e6e513c8cf40098032479401791df006a47d401580092416003c90082891122160406088e9244648a49e886e900420b042d19217244e03bc90e400f801e488c00c91e5005e477c01a91f50012482c01e802b0e4a168c3d087c5243a001c34988be805f00ac005904d0012482c37680430e52485c01792230062457401981d509120264391922900d61c2411f9111231e489a019c00b209a00bc911926b233e1fd4015801923ca48041e1839919ca0a348fa8725067e0f9c6c64031801641340179249244500be005904d0e52485c021802b00324794004920b005e48ac244915d245208fc4a193d11e2616c41bd402f90564802015c00b209a0024905802b2446133c01f402b8056477c37680610032479400792010016413401591df24d6467c1cc80650fea0aa402186ed0012)))) (q (q (ReplayFast.packedGroup 6 0x94660b883103ce058459781e1048e199c0b6936d090e2d34228846308ca0f241148bc317322c3c1fa8baf16ce200c1a688551cee304c49287751c562e02123cc15048b213c60b4227921603049a8421f8cea1dd20f7c68703dd05860f38c17109e30540b094a103eb21546094161982e2e040b0816590b22f520b0cc17109e30540f3881b0e7621546098eef17e605845978437017e1ec4468890303ea059210dc1152a8d07d66f38b6682c3305c42a8c13109e30540f3816d169a110c249816117fe2e642318787090a0c6c3d341ef8ef603a410b937d1b7d079e60b81c390ae30420c7c4e7042e03a43c3949282c32f0c0b08c1682db1a34233844313da2a9467d41678cca154c04d41659a6a2e620b0c8150055056e37a84ac82b31d5c77c414b822a0f8c99b40cf82961c7a065c0cb019e009a0a5c6e90dce2122032c68f0ad219bc0f48221263230ac032841d121d051e34786d508ce4d4448580c1044504ee2368089043d04ce03093ac81df04cc0778a168267215c50f405188ce014488f40f184de0e9a077ca1f04ae04cc24584911062052c34080ef03c2196c0b38979027603c42f881e7028e16242c381491012043c08e87dd1e7629441c58a4e81e31a0441880f1130a095c0998a531e7605240f3816d0bea2a549908a228277052c3408831026603bc32d81e101e223640b388cb04ae084423081c302760bc4511893d1b3a2a54a978a8e827703bc0a581330cb607842f8828881df27c412b80a313e6095c09d8665223e043c077814b0266122c24881e302ce25e42c485f1140904ee077814b0d0204ec12b813302b2056c0b08aa9147617c433480a303ea29540b28a2482c303bc0a5868104ae04cc245849102c2078c0c7896112ca260c4be81ef0cd2028c88f8a53021e17c42c441ef84ae04cc248848d147228bc2f88e0f1e75063e09d82570916123c27d84fd0e7e1d1405b8c35148e28c45508a2e82c303bc0a58681106204ec12b848b091e059c12d896109f613f439d8745016e30d45238a31087e0cfc0908f4082b7095c245848f1592292461a80a3016e297c27e81e302ce25820acc14b0d0220c409d8257026615d42458491091e199c40d873b1d3205642f685f10e822aa478292e282b3095c01b87dd10361cec340813309161244246848f0b0e25e44bf898302ce259c2e181e309f6052479d8a5481df052c0b081330cb2195c3408257091a123c07787a102b6063c51d8ac90146124c0ac8a55150225e4074878712d614e20c7c257026619640778eef1439058e14d890c82b72b6c7778abc81df063c0a586810276095c246848f01de25e44b585350a66037c3bb88ad02b62972077c14b02c204cc32c86570d0204ec12b848d091e03bc4c488850a661ddc0ac8aee82c304cc32c86570bda17c43548ab514721fec55440ef82961234077414b906204ec12b813302c6122c0a58a4302c219a4051911f0882296408781ef0cae19645618aed0ff6211c01b8ad70d52056c3ee85ed12da25ec08241ef82c6095c0518a5903c619a488f810f186a02dc09d81330916124424780f1126e24d44b6897d12ce162427e85ed15861aa42a9815b15ad052e418813b04ae04cc0b1848d091e078432d814b01e225b456b85350a66037c3b987770f0e2bac54484652a4e0cf49bb414b82c6086a09dc1330276196450e813b0266196c32b8257029628e41388eef1475052e12b80370fba110c29d813b0c9e1aa42f68a1f0266195c0b1848b091a447c087810512f2260c0a580ef1585052e4238a05048e282a09dc53b02c61aa42f6813b15662adc0a586a70d1a089c529414b8cce213c55a413b8a761aa42f68257026607bc35386770d1a052c56f8a610a8a14f40f18af1159e3bbc09d8af2829714ec0f786a70d1a19dc35485ed026615d40b1814b0c3a07d412281e105110916517822783c60a220fac2570266122c248848d223e110408789550b1225e44c181670b82078c4048a50829720c412b813302c612442478ad714b2151429e81e315d62b0c49b8eef12fa052c57641ef82c6199c0fa82730cca14ec35485ed03ea19a40f7828883eb1994505853d159d07be0f08a3b0a7a09620b3c491091e20c43408932826704cc50f41478922123411341338266058c509413384ae07bc61a80b702ce051c0b0848b092212340998ab1100217f42e08985109e21544b18ae715ca206c44a873b15822b4c29e84fe8267213c1bc816303ea297c516824510022154230813315de4d7c24989e315b62a2c3c3884c83eb30d447786a90ff61aa440d89c502c6122c24688010ab252843e38d2726da4e14231881525a507be0b3814704ae05840b18491091a290451c8a43145e17f440085c1131a260c427892d138e292401b89910fba28d46b38a372ab228841f1882c82cf051c12b8163014629044278ecb13da29220b0c1630d021a2452180a314b1051e12b8167028e200434081ef03e20784248848d04ea17f414485c126be278c0fa816114aa11844268855158a34d45408787157907d60b3884f04a207d213ac84f03de2aa455a825182ce051c400868102c612442468eef04a2556440a800905e217f42e0898d125a21545728a5d153226446b38a9284a309442fe8601144509464008681092212342e0898d11c2215452e8a2b03ef11840e141f5828e) (ReplayFast.packedGroup 6 0xb6417f8237041e0d44063c44f0cea07a441a84671da634e4063801126a20fec6ec80ab2999083e1078231060d083e179867b05b208dc42b820f084a0b6425d82f3056a182c17f8237054e35c44c882f51b624c743ee8ccb06110a9e98e87dd0ca60bd41f1843102a20b7412984bc841f0bcc17f82f90d22264430d800b0bf64a0c3a881e9106a0c1c6078151096a2f2c7f683ef024a0cf4153916716de007410783eb284e46da17cc2f305fe002c2fd867b263a1f74329830709522edc0a8843107c62dbc12982f905bb1a6c33e89a1080e368211bc2dd046e3ba216ec2f305b2215c00585fb05e60bfc348832101b20b744c8861b1cd6399c59b85fb0cf2194c24888cb119e23344be89a10d360c5c60742dd966e17ec33c865305ba23344d082f90d3513ee12990ba89ef12748bc40f582aa03d227ac3ef235913ce3658a668607115c18144e587c62e921b5c40906d513865bb87b116490c0e1eb830289231ec424881fb132234f2265c155100a1712264c8051961130e1298b6e89830f6c218834d0232380221ac35f086a13aa019c3e3086200ca25fc6f10dea3be225ec86b19d912ee42b886b1a450bce1a883bd05e612de19e846526da0bfa254c8571711129623493f889432c6405f8b3a886b0a94188442590ae21ac65a433187ba0f7c3fc42dd92be1ec468d42a187de10d200dc29f06621094150801b05b9127e27283d18fce275a179c3d106a20bfc24f814705e5127e1e888571d51126642b8ba087a30f44329849590ae2fea1e8c85717f6215c17c835110ae0bfc24a8499166e0d440a38ec707a21a6c4cf83c5a62a0f1224cc0bf0f62234446788cd12ce25f44d08b1707a21a6c31586290a021cecaaa8ef90cda1f746078117132d125616c8b88892307fc3d88d40891f053c1ed8cd6891b07bc631448b8f6202fc54144898a7e25ba23fcc57093a319a22ac3e3107110ae59587b116f90e0e61f8b1e86432cdc05f8b88861319e4215403d807a0c220c6c18d0705052e219814a805f0c84017412588c60492211c45b0845111603589a2886b0ce475c439da68e0a7c2328339084a10fc1ce442b8ca217ba211c1551bf5106e1148ef084b3128424f8258880b215c62743f998062e543bc8c0687cf1e1c5c943a180060e8421243d597422d540748c0687a3182c58b43af96b21e1c5b142d986a20ef419f843f1e82121c20c83d105fe1d7c1d782d887a30ef41a88f4108320cfc21f8d4505fd0f161e28ba0877b215c1de43c5980e085c5aa43bd90ce30821dcc86717ed0ebe3af87f11a7e4c3a1d4c85f10ae31aa1d3d3490e2251421d2c46304bd0e8639d80ba873b0dcc169439b8c6251ba04ac6c50e4d01c62b4839b00e202521cdc045008216b2038c06d00e252fa1cbcdf305b10e56a3885e08717068481043899a020266233868f03d6088c04c80b10ba90e0e8fc9021207e06c482341ed83da4e22103c389040d0a8616c86f305a502d615080b485ab275421a42b990d6215c4338dba84bb0cec14f84450a9e0b5453f80d504ba0ae21bfc1ed19b90df643f8b2d161a04545d64377971e085c5e84375a7d647fa1b3ce6f16090d961f48e6c86c7112c9844361a72e0c2c103435f8e66060e05884ea81cb03941af417b830605ec013435f98920f8c6b543579b5e35bc3f28d6c866f180c60743358c66494a199c353078d05ce407880d0d7905a60b98168855b03241564331853e0cec169430d8832312c36b41798d1e11b498c822302f20222183c85716a90c161ec8e76860709bc1d0407d80fa23aa0b4c169004d0c064338b5085ff215c42f8c2285f7215c42f8cc285f32fec29f8c0685eb14fc5e840c5818a308c4318c20818b214442d8c1e816b032405a863501890bce774823705db215c58b42eb90ae30a2174cb1710b62c4a16ec3af04be019c18842cf803e004c0a142cd98ca33fc63442cba63a0fb494142c7838e3732160c7fb0d510afe2368be485730a1418942b590ae36ca156c0cd004d0aae3bd8dbe852f0d341e78d5685230354a04428d8aa62a32144c40d147909f624e84fc84ef156401d425b8896395a065c0cb26b9096612c825a84eb35944018d4884e704b406689e684e3062c5668107264d097e41b93a4817319a405c40ef81de21da12dc0ef0d7d0966077887a84af112c0f342519b2a3772125c30b272e4c9a123c44703cd07d6330895e81eb115c1d2409186760a7c225846d03d6097c1ab8ab900ce0c5412580f501e62a1c31b809083870d3473b41658ee24882005cc170016091c0e1816d02c90586aa8827d00f23762005c2510016058419f8c1310aa305a0b0cb81048e110c0b08b4d00160c6c4aa8bc3182e21544018c131a6a2e645ff829b01d232f20b0cc1702c207d2122d5472a360ae20b0cb4d02c22c3c1178bd5046230441148b2f186a4bfc60b8245182a002c4b480371036011c2498eef0f761f1c5cc8a7d17fe3aec5b386a90f0e03a41f5899b225d002e005825197aa216460b41e78cd22664984804701bb11ac06e80a92689002e0f38c1704a230d497f8245182a206c01b936d090e002c231846519162f0c5cc825706f2073c72594df16ce09fc3b4425783ce091460a8251090e322c5d7936d08c62f0c1a684651732305c0518b4d08c2078c4188b0f029e200c1d28855124a304c715821f1701)) (q (ReplayFast.packedGroup 6 0x3bbc40c45a78b4e2e7a2fbcb7f04a62d920e1c3cb038517d6a198d75041117be3ee80328bd3537ca29440b869a0a6c129826f07963c94205448d8862094c24644e188621382244c6550911179e2078cc086070f8c181448d869a0f2c24645d3900220146c9408b8116088216ec65305b9058e27381628a6718b4299438b869a0e2a265c601099515de6ff8576875719b41d545cb8d0e33122e2c65b18fd170e3408c8c82030d7408040c586ba0312107c191041d11362268d448133026436a42078896081a02bc83700ad16f65fd89cb180d16ce20893048b63110448593511a6a043c05b928312aa2d945cb873b2abe2f022c2c77717f9160e59f8b39167a557c5a044bf9dde12fc256453f8a7e39ec1598f548a7f49cc2de92ae89c30a6c18e83d0880b10c4129840486d70dac15b44c992c625ec6a344058796384a1f2c40d1c190f461a683cb11310ee605f8b7486430c845fd43a989ce0f421c5c3cb1a1d0e1e1fc87870eee2e7218bc34d079e14fa180c80109910bee20f873885e711241fa8d5c85d71f1c941424d80e60932174c4e1179d09e6234827906650ae623288c0854b065c1c54231854a0c52080c0c50b0a040411883a904620f942db86910d321a5c15c82e9132208b430d82eb1dde4d444858c8b263a4a0c10f8487070e1f1ca1a8f0315f508ee0ae8eac846308c411d820f0b620c02080c10105d90ae642b8c30843b22f4819407f8bae01fa080c101087a087417f8585018a16dc0c48101057205442fd8691062d0ae613282fb041e26442db86910c3606242fd8eef233605544338cac820321ac20282b910d6040410740c5801603141dc83c505fe08b427682f309de3ba21e2c585060d0ee6062858505fe13b417984ef10ae0b6459b8b890f620f1446540c586a203142d98494818b0ee42c180c48b673bbc17f45b19dde0bea2d4c501120a379a080cd330201169e0748c048acb1d0c667434f8fc215943ff834f0fa516162c2859990ae2eda063ceef018d163e1a184848b1b26f43b345858b0a32cc1a84589900a2f2a2c2c585041e0bb22c2c2ff0b07112442383bc84eb20540048d49100a09d2244c4890f61160611481f48a4f0d3422b8e2b0a4d117622e94dc8afb103c4e44579a0ea47ec0d391768aef455c8a281a32041159e15a91c71c850b360c882cc8ac3004c09e44e98ac6261c64a40ef89d203ba15ac68105691556230880118e911e61f4847888ff10c414d847e8aa316741cd44bd8536200465e4309897a4e0a182c879124a0c12153c681084620240aa82a6831f1a240c74303822a06ec18483028a9f11840ae8809282e390a2a3cd691b4609bc68343098612230a08ec7e9023a36749aa95468a87053c1ed8e18859b1804166453f902253fc165451f81d21dec72f95312861146ea8283c6892332549da8e5e891b4b2c08e8d8088ff1e1c4f440f1900a0f640ae8c95125603c21c4cd971acd0b2e2198e048557393ca70881082ff03a415541058cea4caca8e82ca817b158c2f981f880fb01f458884ff020a05fc05e8b170a3e092e456868b106a34d4333838882ff02f429f848c820b2c240828b17017a14e4345851f161634d4a50881b03be03f44548aff01b212443dc87872149041605e853924f61a2c3348c3509261a5435380b70bda0bc4125853b02fe041213ec0472942206c01b8ebb0f8e266c243417f95f22c3458588a915fe1a1c273942504f9041607e92ff021e30d405b866903d2146c6318c6707aa11fc0f1868709ce09f432b8e951d2e05fc4b2856112fa1934082850f0fca206c635453f8d1610962ac81de817b2c2458b884f017a05b458a40bd8a7e14e42128663162a34d422194a1162e03f406c849100162c2c4548aff10021e1c85380bd214914fe58b884f0a72109458a881b11de1f0c3544425961210944278b16884b14e458b8b151a6a05b42128b0d00162be45858aff03c61184295c4e70f0e14aa29ccb1710aa2c4a298ce8728a514ae32b88311002158c48b884c884b1a043428c5c875727142ce835a874b1e1c0748162852319fc6d4427d8cae139c29e827c82870d3472482e51a1d01f62128b110a56050a00dc33f07420a7c232843f00360e9414886d907561e4c03e452ba94214a628f8b16874f0e9c004414389fe2c442128143162e34d428f448b909e31820a1cb09162e050c2454389871233ea292d4e702d9122e57e851f10361cec57f829b15ee2bec21b848a8287028c57c8c351d762c5c0a18aff16162c0c40188de828730d497f80470882118ca95848507de050c28e851f909e2c5228ed28311de384228dc0a31861122e18e848a8a331cec912451788220a8c00844ff89fe2c1225dc859097514363f6806289ff216458b44fd80c64d9225dc86118d51096588848d09762c4c27e93110cce20d4212868d115a05b41c486a4884b109442a8c5889fb206c28f80370dde1c7a212c42510aa30c2212c855084912ee25d8b12894b0ffc25283fc897b1c4ca33831287bb0f741f087f8897721a442a8c4e89232bdc05f8afc891b2c4c42e8b14884b12346204317954e466a181c30312bd0c26312888a818f087c063420f892a21ac107430184620c02107c20f07790c0e08a8cd285f30d3418142f59b1e12e46c642dd8a7e224a15ac15510122aba153c92b155d08de3c38e06841f) (q (ReplayFast.packedGroup 6 0x15c5d8800f1032124c02b807500be20642208379137e0f245e28c0916d22e0c1a68253086220143f485f306da22244164075801e4c4440c405faaae2062017c67503d24c7494194df0a1e00ba007c05f1902003c5c5805f1902003c03a808b909e2eda03ac07500be028c640800f176a2cfc5db95591746385c5d5407580be32040078ba500c721645db405f801e0bfc02b803d09de306a01ec0571761003e007808b04ee00f4051816b0262358c42c8d4a801f017c00787eb0aea022c13b8669007a028c990868d10760d742db877104ea05ac14486a30076071c0e98dcd044610345228553065a018c23a929a80bf15d413b8669007a028c990868d001e20ec1ae844b00ea017a045c2c50b6e00f400782772642028c045883b06ba20542e9825b02d604c43b883571b6236446908dad1fee11fa12dc03d04ee4c8405185b7001e174c40a808b0cd21a3441d835d0aea1fac3b8816b05124adc12d832c85eb373411182c7881a2912144c66901461a341a2825b8d46071c6e68223081a00ec2a98a4482d719a4346932705124c22045c03d001e09dc33480a326421a3441d835d0896017c9bc807584b64c2400e816b011601d403b88610b6e20543b883570ba64a4c8e592f30b764c040e982f507324b32162c861001d09de02b800f107600f41ae85b702063b4c1bc8e4b07e61dc46c183bd02c24a4c427854680c7353c42a8d4c805f4ef4031400f80ae00f40078b9b01462e8442c8b8e801f00f4017868d0cd2003c13b82dd089e242c44a94a119f629141634277801e00bc01e827700761fec1624277805e09dc01e400f807a00bc051868d17b6242c9a88bdd10aa1a8c01d928317b2071c3fd875f001e0882017c057007a306c60e802f10b22f5a017c057183a117c340951d1812242c0878c010f0e20043f4884d13c2278c4f2897b26be242499a85c30cae05245fa8dd926163bbc06f8b83005e3062180c85916a900f601e8861078a0de42268b4b007a0f141bc844d0b6e11044aa881506ba20ec3b880fd0fd6102c1809142889b0f14220895506f200f42db881506ba20ec3b8842f089a303c5cb8bfd1c2e2f02226c0fd0fd6102c8a1442f90021622205c84f07a90f1601e884f17b90ef602b8c7285ff015c4278c1c85db213c5d0422d909e2174610410990ba2f6201ec109045a00f2084c10905ba00f2084c2ed021200f444a94a12a3a4d444859283016e043c39d885917f62e24607842f0cae0bfa176c057100e00f216ec85918450b164348c1e845b21645d04109807a21644348c20820b21a460c403d807a08b40828109173e00f41168105021211044aa82c5195e32fc3c3838b19390b1622089551792385c602427f80ae306a084c37908823bbc4aa8109167a1a0441881e317262e545cb8b8d09ce195c274426b80ae2e6a084c90b088225549a89283043e1cec08780b706ba04242c18b3a82bb057440490fe8213078c22089550b6e2054485931d021220d40f4935125060b142148451043e3bbc1bc868110620b7413585b1100214ac0048bbf09c22d8a135cb7d1c2e2dd2082c22d06ba041413582ed173e0d7401e822d020a09ac176844112aa2d4c13f85a726262f22176c379103600dc3b194df0e3909fe3bc87871bf1041601e822d04d604142208c1f173e1de44aa8bc907162db2082d2ff006e556407f80fd070e041442a8b9c820b049c096837906ba0414a6f8969090e0bb413f899b077909ae116803d0882015c5cd8b4f12aa2f1470b8c00845b00f4116826b112a2f6a135d30b065a0d1407e8b4301fe2e3c5e88387225908b601e8bdb2a3a08b45a14243853632f2116c46103c61a045e98b8f179e14ac5e8403d807a2f746118673223e049c719930b08823bbc18280372ab20b042c7899b08a2121c18d8c0717122d545d08c210a3e2f2a01ecc2300ae2f74220895506f207c498e803d0f4221b44f588e706ba37dc02b8191048608b201ed283263a0de41ae80fd07aa03fc1f6928326a211044858955263a09ac1bc896929be121c13f81cf03a600f466a8d05077b17cc745435189862e22183c05717ad0c1602b8c1c85ff24044be87fc85db2f041c58b6485b30c141fa9508845b1624004420f81d22eaa105c3fb090d040659580e9163d015e1a88057077903166058491178d015e0628057078903161058d1f02020bfc27780c504223bbc774822d0bf1082e2cc8057877a0d4402b82ff05da3bbc107405785b211044aa820b092607a41ae82ff093219d498e92830e364d4410f87dd0dde537c3fb9533003a02ac25494a700ae10c4228846710ae0c1c5e58b6f03c6102a16cc35105b20bfc1ae84a9060b3d0419f841908990b662fd820f05da0b6417f844312aa17ec15480d9086234d424c84951dd20a6c05f81e1045a0c1c3da800b102a215c5e5858916de0d3422b8e7906090b661a884b705b10cde3a7814f18d90b6634882ff05b217ec40c820f08860bb43da942312aa002c725800910ae162216cc69105b2206216ecbef1c2e2ef216cc2ff088617ec1078ec706ba1264176830705b24c741bc94df12aa382c004885710420b745fd42d98bf60b6476385bd10ae2fec59b83371712122460345bd85fe17ec16c866d2aaa1cec42b85bc8bf33b1c42b85f917f62d545d082dd85ba301a2decb890b7a2cda2fdc2ff0d22) (ReplayFast.packedGroup 6 0x46c5e380e717b200dc5d987ef181612d4005868b0cce3084230868926564bfc34a8b13021e0c1a08dc0e717b2044e1328bb281df118c1a9843d106a199caaa8fed010e4efc1a140e790b23082062cbb304220ef4062846f045e07da062cc21077a2f64062803701c103165ec83bd018a1a2c610884f183e199c67d81df0c2a2c4c1148b330ff610b2070c84f183d0316610800b10021f742308689176608441328bc713be205410e8c1f0fde302c06285c3130a4d7c4c5897b13c60d3c42680e11626062411483db1666322c8dc40e18be6158c5d98265178e3084344883103c60ef450c8c812aa62ccc232865b173a4cd427485871c2e038407387850efe046c089825901dd08764278c20842b49ec60541f798ee320458941ed8cce33620d8c86929c906b6460820a8357045c136417f9a5e07dc695417d8d121184636821481ff03fc1354165886e54a415d41478cc20b5207fc33d01eb027c1de40d191a2233c481891d06d5032e56380cb035640b2065c1ad27924512063c0c7043a06e40d8901e818f40bc8db81af229102ae7588eb31c3a065476740a38826549c392403588823bbc01a80a106f21474a4883fa806b028c1fd8463006a4db2051c3f3011d0286220867510864bfc4cc80471d76386c4cd805f0d4a1a2c005408f85fe09fc01e890b26a2043c05b808f04d634d41de832d01420d5c05a83fb268d02861e2832b1c3e54d2047c08f0659027e42a8304811f0bfc13f9351016e242c0878675078a00f41a6804106da0f2c0288357016a03443ba832307320ef4182814f05f21a24494888502fe0c92028c43105360c7412987f3056d01060518041028e014202bd16f23e2069c83340418146002c02f832300ae010400580a3011e0f14135832510121e1c721856713c60dec49388b901ea00f2047c0a30609015e2338441155a015c241408d902a41da02bc33d0082002c02f80a307920c8c1e28325060a0ef43bb85671c0e0dec1a688b900790106051800b00be01040638051860a213c13f404188ce110402b930b0b1e01046ec8467044618c49ad80a900a2011c04480a105ee2ab202bc0411bb2119c111863126b602a402880470016017c220807d148a267402b8089053e028202bc0a30ab603fc02b83bd07320c942a0921b2112066c8e140418016017c233844103d205f40208ca50c6218fc9ad911f008e02340558429075a120a020c00b00be05dc0be80cb00fa028c113809f0082279c1569457011d042e2bc810b209206a4814410b835a06cc8ac408f8c360b340c683ef0216107c3b89091034e4612020c17d013e089c005805f02ee032c03e80a308820304a08863703da0594020847f011d05961f783b31c72186c16693a1083e1dc494685b524ee424496e90f125ee016c1458c8e80830b3430d94210216107c3b8804102c907b60be81770196028c2ad846708821f242424165a12206cc964410b8c360b3420f81648143119c22081e903da3294111810b014210a431b911e83db119c22086310c7e07b488f447f815e289a041c975010631c222bc5090ba911361a98fed08c60fbc40783bf04f60d0a216c68b2929015e02b8ad480fb015c03e442b80ae361220fc0571b05102e02b8a14878b015c5e243bd80ae30621ccc05717e90dee02b8c0886db015c5a7435780ae2e0a1a2c05716610cb602b8b68864b015c600432380ae2c4218ac0571bc10c2e02b8be6860f17b424742dd964e0b745944171909e2f6a084c10902e10b7629e8b2a858f0354a8142c5a332131490642c18cfe21344f189e526be221429985c0857b0fac3d9428980ce107c18a42778c12123a13ac68d268a189c05241fb845207ea139c3d307ae2ee212fc32506462f6212dc42b17dd04862068120849f19a44ff424186f62aac00441d38eba19c41cd8241151905be02f800b02de0b1c15e416b8cd2017ca59800a80eb017c0058075103104c628a830a816b018c988805f001601d405a4105820a340c3f38cde820b1f943f48ce0816b018c05a810502620cfc3988169812a532a098c0571c0502d602b806306f204146c1877104e6017c00587b50e4a0cfc39880fd016a05a402b80fd1b0a2d3c09691430426472a082c063043e4c2c02f800b0abe1ed407e80ff020904b602b8b9b183a2d3c46f8c00820b015c5cd8bf518322d3c3208c0080c7017c005806300eb1854345869480c7040c02b86750fbe0414183405f80be003c68a806300be3204081406389de017e007805f00c604b424980750262213c42e8d888263361c42a8d8a80c7018c098408b81162ed2098c0751749018e03a8062824f1ddc2a74075801e01d4249872480eb017c334813100ea033e067884f03a5033e5ee8861184501d602f80cf024e003c41d82bf12164c74a50810f0fba01d442c8b43177205ac2188b7680eb2f74216807502d62f2a067c10902e24c74a6f80ce821321840844127824e071e427886117b904c6098861722621aa4352863b0b5a093ca1c4127801e017c09381c703a721645ed41c785ba36f20b8c17110aa21646dc41719b7a21a4704412788d219a40f4844f2a3a242ca90931d2506049c37787f706b2097c14f82a30a2e009c16093ab02e105ae1a683cf1cb6359a096d2ff024e04b423283790926206c01b952b26220fb44cd82c080eb308c15f8b5480bf))))) (q (q (q (ReplayFast.packedGroup 6 0x3140f78be084a3213c6e7424b8616038442c885507463474a508da481c30c2c4278beb10b213b410882f104962364070807d179a556411380b481c3084417889f501c1092e18584ed04220bc446687b1164e213c125825125fe00dc2d0927b294a02d428e8e2484a321645e6424b862a118410882f1117235f442c8da725fe0de4087807d07c637f4119d27b1bb508c66b98d9d1b81030e08792ff0185087e6f68036840f4a7c745853f07024aba0fec4a1168d070e8558ffb033642a20d7c1af00f905ce56380cb033a0a920b2c63d0d49058627385ca82a71a340f58667106a3cec0b68de31036092c35382bd0a12070a0a6c22f046a2c62097c4eb0e6608c205ec4b11e9212ba05ac8150012094440088051b35023e047803c80a300f405a8051025e0fd4aa98417040d014601e950b016900f617f8051103202f4132803c817b2064182885514d2039a01ec819068a0c1442a80e7109e09fc221832d007a3bbc1cc80bd06ae036471d80bf09f502f605e80f585fe014205ec0bd0466118c12a83f3029902f640c82ff02a602f41f78051813e014205ec27f02a60f242338345007a03d43d08eef00a20e641f9865f065a0c8c08a80bd02ca4db41ab831b05f2094c06840bd822a3bbc1cc865f0866110c0fe88cf123a02f41bd87950cda0d5c2f78842817b045477783990cbe10cc0fe88cf123a232c48387e90c1202f46ab8371114e002c20484071a6a0a2c14a8c9b05de09aa0a9c467029b0bfc6fa827e825b10f427a40a78c2a075a028c27f00a2039c191881905b23bbc1918357014e0bcc27783f501b20be41e2826b065a09bc21583d921be1c6487240a786ae3bbc1cc8443078a00f40478431068a0be41968253091a0dec336955510861cec3ee952d123e240c6f38d3504d5014640c827f025a06440738eef00a205844c8837b08160f141cc836d0cae01042338345060a045c22d817306ae02fc21b8a5b11962344467888713ba260c4b38883056a002c215832507b6182470c834f09ce1a140a48153029a213465d87830efa037c10f8ef90e76140c12c829d014d087e3ee882c82e7264419f87f1090e0e140b9416181ce04b40288eef08860f141cc808f007a0d141a683cd022a10cc32f8ee1119e24741b787dd0fe2210c1ab866d09820dea028ceef08860644a93816502c20f141358357011e00f417c8345069a0f3408a80510659059610f8aa104a905864c884432a4e3bbc1e2839904d60db41bd804108ce2a8432b834501b223042418357022e02fc18d8161065a0a6c0b2826f0e7642b41c28ef8825b06440738211103209fc777812d04aa087c941808f19160cbc243412d9a6a0844215812c871702c42c94217842e045477d430d86764dd20bbc46b144e088c0bb830c871313cc275436b903a001a1a9d38127050d0e1a1819b032a45521a1d197034e452a19bc19b20510cc60a0859325210cae3628f62860f1044242420188d2146a068c43101a2080217cc399017e0d1211ec2a902bd013e027823c85ef18246eb42e797a608d459642d58ee24fac962404f9596013c77a42cd817e2dfa165cb35109e2cda161c0e710d221545ee42058cd2081400842bd8d3e175215dc9450d490ade95d92bf09a241c20b9c32306f6182477783990616188425f84f681d71d8c075407b80f60f1c0b98716854f0ffc1988ac685230e3c1a983fc84db4a1c94785bf236509168ce9049032a45620d7cdff0aee09140ca81af233509168238199205908ee074949308b9087631a878083cb0a440f2421587b60cda0fbc3e31bf9074608a822918f5070e34684248287074455740e781ce30841de80c516a2087460f85b702da21645ec40e780160ef410e8c1f0cce20d40628b510d1a07ac0738bd91e7655540ef8cfb08ae156208cc119077a087460f8667018a12045a84119877a03145a8821d183e18440b6811881c349ec00540c5877a021c58980e103ee070c005808716260ef408c80c52ab200dc5e387dd02862e145b583890809050e08c8c211062021c5899559178e070c00580c5086608549888b6b173a0f2c724814307a20b9c1c541c3810e2c4c1de868b0c2a1a94062835d077a198c08c80871626089c3b88c1f181619945fb89db170a10fc3f58615262225545b5874d173a2f1c1e5826f069a4a3416588211232248c0e14215810e2c4c1de821501c32ccc02f8c210016089c07042158232021c58980c5042a302c14b8bc72ab207da10acc21010e2c4c08c821500162004004884f102a556460f4215a4f60ef2043c08703ef087460f411b9bfa002a043c0870233039c5ec40878236002c0628151010e18041f18c2108c2064410881f71bfa04641148bc7102a062459988ef047507de087811512162cca08cc443077a118c242831b16d6031408d800b07c6308423086672aaa1cec01b87dd1bfa08a45998c3512d202dc1228b84810f0ef401b86672aaa1bbc3ee8c21088620d41ae8c0b054e04645e38463090a1fdc5b585c30fb2021c4c2842912360b0c0198b8482370ef4345811b045207da08dc3bd0d16046c0fbcb3303be1fec2ac411b818a0ef410a81151b3a233c4638b6b057a2fa2062c3bd176630843448461018a039c5ec811b178e087460f80370fde07dc6058b33096a002c1138b13022e09da113c68b0c2a33ea0fbc3bd018a) (ReplayFast.packedGroup 6 0x375452d8d2d15421c9202ec07b00ba3bbc14e405d968a031418580b300f6038401b881b00ba000c0078b2707da08c43d0865f0f62257c0f740e180f60c2c16882a901660174001800f164e0384118865f12be35fc42a81ee81c301ec1688b45018b2fb40628bde818704540fb407b8166000c0078b2700f607d45f5407b974e017602e8b45005601ec5838bed08c21a2418580370fda206c001800f164e030c08b8a5b03f6155413b8bbb01c23bbc16880eb089a34aa070c30b001e057ca50931101de215467c40c38616000c0078b2701c237043d88d292942030a070ceef018721546e9407b80ba2d140158b07001e2c9c001807b016b1ae45f1407b800600ac0078b2718aa3754643811714b6100c2008d2d00f62eec13b86871b9d01ee1508d591fda0c6c19f8de51932373a02ec26500ba02d2001c30b01c2000c0a98b4480070c2c07080370fba233c4be88cb262a00ac0078b270006264403d8c571bae0bdc08b865b0b1618a49dc811c80f7038400188cb262a00ac42a826517761d3c03e8eef18a5000e18580e1103600dc3778003119e231c46593150056003c6228d7f13ea1d3c6bc8bbb10aa2ecc7778d7319b603141f594df018605043fb83590fae01ea08ec265177503865f680e10166000c4659315109e35f465b82650495038605988cf118e0c2c34680e10d4e1aa4331811c81c30c2c00180b3119e231c070811d24f62fb405a8265109e35f208ec5ed06163cec0a4802b001e2c9c30e94e70bb62eec00483db100606ec08b8dd681c30c2c46580031e76052434689830d4a198c0708bed016a002c2e182651aed0386185868d115a0384a3482ba81c30c2ca73868d0d4a198c1248cf101c22a842ac40e1801e057c06c90c5104a432a059c02b160d000e001829c81032154073405da4f60c2a001d53f023a0c2c1ae88cf118e00ac00780030186050402e877115a2456a02ec35d0056003c0a0830b0186206c01b844329423bbc33387570ea2537c3fb807d00ba0d643eb83e300f618740af80d9216a2084857407b8616110c40d87570cce1d4402e802b1dde01f4a50846300f617b4040407b8d161784a33807b2705000e08e84630616003c5938433119e247446388cb262a00ac3318147106a206c01b844329423bbc39d87510fba01f41f1811506de0dc41a585250296038434586130ad21f1c00184290c9a02cc27540e1801e2c9c5f680e104a605fc65040e1999233bc0708c96829700ac777807d0616528401b85ed0b4202060dd81c1029202040158eef00fa003c0af80d90385051e1858663001e2c9c46788c711964c540158c55022a0f8c0a3868d1e76324c35241479bd232dc0158c55061627d4119411d823a2eec1a6800f164e10cc1ae88cf123a0c2c01583cf052e051c061821f1ba9051e08e8bbb0616233c48e88c71196248c015800f164e051c03e81150296298c3ee80371bb62b2c375804e828f3bbc2a98167275232dc6b38dda823b2eec18588cf123a232c491802b001e2c9c14b87e7029601f4628855302ce4ea46168d67001500ae015872480872fb413593f4805700ac0218ba707ea121c19f8b78808700ac185835d00860bc408e927b044e1854450877124422084415800923fe0fcc0b4411d8056010c1788b7904de3d02021c30b001e2c9c3da8aa126423b2c6958bbb062e34a2015c30b001e2c9c0f082a900560cf4021835d023a0bc43da816d02ce4c8479d8ecb001608f406c8bbb029222843b88317079e201473a85271aa504765af804305520c2c0078b27023a051c0af8be30aa655320a3c04307c2094c185802b03620d741548e3707e602d2021c02b0616010c0a381b18c2a35ea0a3c2f1174e099405a404388ce554c5d3402b890e0fd45d3830b090e0fcc5dd83f50792003c5938437069a00ac129804305e20a5c05a868b24f6089c30a857f1baa2b446e08745028d010e185848707ea0aa400787b502da059c765877115a208f406c8ca721b500ae1f98bbb0616003c593802b19e60a5c18b82f10f6a33d2015c6630c2e3b2c93d8741192e1dbc67a400f805611040d889550086315ca9d802b0086315c0078eef10aa314a021c2512a7e2fb401581b108c60c2c97f810f00820bc422084610086002c72c8dfc80872fb4185800f0ce61a2c010804310aa3792128c02b00822d120d8c00f00560c2c02082f1016a1a2c02181b12a1a32e20d8c00f00560c2c02082f1016a1a2c02182490c2218542f68bbb25fe043c22c81b11bd2315c6eb87e50cb20f6c0a7848f037618a464888c483632eec22c800f00560c2c02082f1016a1a2c02182490c2a17b497f810f0d12123ca9d40438ff6077a015ccf7001e06c46d288950745003e00782f10082377a007ccf7179a110414e952717220c2c14e84412a4e00ac007804317d9003e33482eb0a3a1aa4a8a800b001e1872021c041053a00ac19f8b4506362f840218d3a805701045a282a508820c2c2428463177619a45f68251005649ec05a425184a2213c6e3425184a2139c70b87870b96548c00542a5853a1104a938b90853b550c5f44205a20608148c8426f88c602d2015d31d089e1214243846319162eec6fb802a84d72154a88425983ce0fdc81f4255868e02e41a4424b8e9e2eea0f7cd1329422eca062d4b704960c2c070821105e22de498894a11722)) (q (ReplayFast.packedGroup 6 0x1a140b1c7870562058a160c03d173e054c59e41bb8e8a19740dd89050581090e01e833f067a0c6c777866502ce154c353803d0d16002c4278b871002090a178c84f173d0bbe4278c0485d7200400542c5909e2e22121cb9f180a07ec12141e396a6213c5aa41ab972e2c7c5c981ab16e1073e9f5837d0ee2456a082c7dd020a10f4132818b1eee0d520ddc4372a9d06964b8876682af06ec01e8bdd02ae073c0d2884f03c62f6a0e7c0cf007a06ec0ab81cf160a185c0f1cdeb0585073e0ab81cf164a00f4345800b17ba20043468b430cee05443008229060626445d24157837600f431e80b70586154c0ab8bd3019e1d743388ea10d51055e16181bb007a1a2c0058bdd02ae2c1402f8b25109e0aac5ed8d33174906ee0f181bb05850b0605f87450a010aee19d81210619078e1618bcf039e2c9432f803d0d16002c5ee880117a2139c3468b431062078c33b82bb17a6158c2f988af130a04742e042bb819e00f40e78b250cbe0aec58286170d16002c5ee880117a252845bb80bf04fe047487585dd21e50aee01e868d16862f74230868b0016106c5d2826d9322033a0e7cbdd109e4d445ed41bb979e00f4345800b17a21a345a181cf17a606ec34e8617160a04741588151058a08a459288ef019d073e01e868b0016055c58280cf00be528406c41bb807a1a2c0058bdd10021a345a1846117a218c40dd805f160a054430082d90a7622e408e8ba51c7e0b04427898d0ee61e1c5ed892d171e1474211823d0db211a45dc41bb807a2f7406c94a102e106965e9803d0bda1a2c005856317ba20c43468b4303c62f4433b880102ae2c1402f8b25023a196c42785c117b626144bd88af1022139c5d28bcf1a660b0a0abc03d0d16002c5ee88010ac61a345a184611062078c5e8867702a231d41148855155e2c940738985131a4d7c47089e31c622134067852f112a22bc32b8bce800701ec00181a512b500663928019007a07540e482a52342073c97f86a90aa60b1c79d933d07ea0fcc00581bb02ae1f0c3de8abb1b6a0c4c2cd82d704fe148c29f826d1d162b720ddc1d50392006401e82a51c95006615d91a103aa072400c800b056e06ea15dc03d03920754152d4b304cf18cc19a913f0ded01d64278b5280ab089c3b8401980320aec03a81c903aa073c163826708420a9459682ef00aa0bac58c42a580aa077403d82f1054a45e2178c1f3054a439a0eec1dd16950bbe17782a518dd0bbe15281dc85d701ec8dd933d1a19099e01e81d5039e198c97d803d0cc600640ea81cf008a4bc4331826685b31aa401e42d1807a0af619a94b282cb18d40b2401983aa00f400c8724857700f40ea8de3019d097e5ae825f171d0ade19594ca856b0474977400389c6000a159c4dd00050ac629e8002854b181400142a189b6000a14ec4df00050a5e2ff800284ff17f4001427d8be2000a13bc4d7000509d626a800284df134c001426b89a2000a128c4cf0005092e266800284571a0c115421f8d0e087a11dc687047509261148542848304dc13a423d853e145a119c6eb27ad07b60f6803c84633bbc13e422b83c613a210fc45f074907fe0588434803f007c2b041fb8b4e2d4a0fbc4d9000507d6343811883df51942b4839483c3181c0014031a6ca00c41ad41dd965a08ac5e941d7966e08ac5ee41d197a208ac59541bb84821bf20d8c07d0c2e4e2a0a5c14b01cd06be34582ba83472d8c3bb8b6e8143161460740878322028401084412a4e215404340a1801620240108041072606240ae81510cd2205442a884f0c020f6c07385a7238a46e43ef8895191623bc050415d80820e4c0c4800b004205440ae81a300160104073849301fa205421790fe8347397c46d935f11ba22143418c35016e4bfc0d781a30f461eac3d0810f02964c445c48b6f2a6a2edc09c8491181d06be60385450005068e0d18c06834b195c26441a38a6e18b4265415d90aa002c0208393031220540ae80e7092603f2010cb1710aa2c5c0d1807d008219a457c80e70926008457f8b0b1c2e002a0d1cb1710aa06940d18c62834b039c581807d0cd200840058041092622a4985844108c6121418d8afd162e12f457f41a380fa317c777848a83330fa4272419796ba21645b7414d829a2d0c1148b2482970e1c1fc877b1741032e0ee818d00f9031e063814b019505fe0eb81ae82ef0ffc0bb83fc82db118c1fd40c7818e39140cc81a32049027e04f800282bf152c001414b832e06940d09026828f199c01e402ba50600aa08ec4b90005046622c814f03a1045e300845481eb10bc00540ef8afe00f2075c68d0079038636780e121aa0ac487640e1855e0acc93040c582ce00f205ac84f16d900d6456803481674d1401e409f856e52d483684d52571023e1b28366810b0214001407b893a000a01ec819006b03d4231803507de00f4223848280bb172431485c6806b2064047803d013e039c182884f04fe19d43ba8463006a37d2021c60d000733dc0018bcc80574d9c0a0400f887a119c3468c4b115a3ceca938265094d000e185800305e2054caa04003861601740a9800302ce010a001c30b00ba054c5f5802b00ba000c0078b2703fe057c550885d023100ae03d8003001e2c9c05a830b00ba3cec346802b00fa092430e94e70bb62eec263800880f70c2c02e8153000600ac0078b2718aa) (q (ReplayFast.packedGroup 6 0x506c6a14089808200a4a908106805b02dc0208295053200b406681c2805b0a6414a80dd07ee36dc8e8402980c201f4020803d00d600a4225825704b20f4c0724029807a01ac33480f300c20104a198d271d76331c17a9039057e350c236823d011238bc014904105be0c6c1a9820320861e84125904514961f0c188904926e200b4149903e81e701840209351007a2114334806b0bea03cc0838fff20720abc5c48b8710a62dda083c07d010a15ea079c03d264e211417a810700d619a49a8806100fa0104181834701e614eca0782411fd204dc1ff819906e903ce9938999081a041c0db80f305aa47a21a3c3490ac90b5607982b304d647bc26291ea81e71a343348c2b00e621149a88041068203cc09987c907fe066416a4303908a010481e834906061f2482243038a7600ea052c669083a1054052930884071db43a1855903cf0c0c1aa4061807a010412f81e7198e229418d8669047a11b4346806b05ea350c1a98a45082a03cc0f486a500c2002ca7385d5092e0e22030c07d04060dbc09980611c5e0ffc1b681a7068d0dbe2db861c868f41bc08e847717a1080e23884e483cf097c01e81e706de19a4522820300d601f402083ff007a097c020834727fe00ea0f3c25f007a0bd403586690d1a01f402082251a8630ac0f3930900220d046938ebb07ee062c710861103650de6020819885eb19a434682f486df097c020806d27fe010401e935100d60ffc18a857b03320de2120c999082a1034346866918564c9c0f580a50716270a0dbd3a10b2e09020d9c1b3253206d482f41b3836606dc832406d807600f2035c06b00da3cdc4d1932680d71a346e6822300d6103461e4347868e06cc0d49022868f417c0d3916c84bf00f412f94a10082033a12fc44b03ce0dcc020930b00c601f4139825f108a19a4984868d06de02e41a383fd06f3021482f43738082065a12fc041017211dc12f94a1019d0dc602083fc86df111479b822086db40948b9826b22e10d3e1a7920486cf4aec95f826b20e10d76930905304d6496a182c305056609dc901435b8cc600f21abc7ab0e690d561aa92d4833f067c95242078356081c8714355a5ce09ac843434fa08a09ac906434ba08209d490143458fce20b2181c303049609d483c4303a59e0a8483f41c387fe38da088c1110b4a1b040e1801d27050a4690f9049056609dc9048023242106fe14883fe822f0fac0df40c3845205443418601018604541f181170606101c462881d1c4506fe04281be867f423c13a92ec85370a6c974908b04d64b5a19ed049241209ac9084251867a41fc847825120f10cf619e92db04ee4b3a19ec2b304d64bb219cc2a1053a4b6a14dc29b25a209d483d429b85420a6a19bd2c720ee09d496041c38d8612ac27541938386069c0c98ffc848b091419b81a7032640d219bc337229d0cd61328147019d0cbe03d8bd284cf00f430a817507e2099c0ed432b8c6218cc195432d8cd200f2195d4130bc10c9608e853480bb047414b805c8647034c24342d380fa14e4777852881ff034c88b80fe81470ce4232829f087e141436c80a31caa4d04169837329a9038629f827701c104ee18e813a833f4194135929e82f309dc12890608277094c0cf4091812204ec0bc8acc862b12ec355430da8d20c2e3de8312860b410c128904085ff0a0c17f82b304ee4e3489942ffa26a09ac9c6913885f3017c00542f79e8210fc20c839685e741f4125908285834b64975826b21190876056821c85374204125908a851b14340f6421d8a1613aa0d5c21d0356006404e41ab8356514c385828d04ee2084955428d8356514c385882120d506ae0d586eb29960a3413b9069103e41aa146d2a9103e4aaa10ec70d292e514c35981ab83560acc41292a283572094834419f833e48fc10e904f04ee0acc0d5923a84874dc406541d183a22d2210ec19f247e1ca491d826f04a2001491c88e5043a08ce2a9803c843b00f40cf923f0e5248ec128923911ca08cc13780050a0e1bac7168f2703b2002c2dc934d248d0766345866a837703f407d80731e75067e0cf923b0376413c10e8243000a092c91c8233008a185c308899d03b1090e3928243043a473c0dd904f0aa651fc03e9237033a06a48d18f3722bd090e10e91cf0376413c0cf923b03aa185c30a9237090e08cc23a92390e4a002c08e8dad00f6154c6d5421d8376413ca3f8487103106ee01e81bb000a067c91d826b24721e648af91cf034e06c4289855301ce49043d19575248506ee0cf8275247506aea4b9238833f1ca4827803d098a468c3869469222a473c6e689f9033600fa061c2290185059e00481b5033e40da0b1c1ab173d034e19e816302ce034c5d0416782c600f417b8c2281a7058c01e833f0636090c5c48b6f03762fec0b3809d02d6034a0b3c03d02c60cf40b383d501fa19945b787c50f9209a435386a900163bb41cd8a8d023a1bac02590170966021430b8b1681a700f42a98665067e027406986a70d520874146861712421d649eb41bb853610e401e865d0562139c3a281bb166e30d405b85a88487301c0b1c84f067a00f40b182f7173d058e160868908c20844121833f067a0c6c1798c0517f22e1c0fd816285e70bdc01e42c1848600f419f833d0636213c16082f316a60bde3e2881a85e7117c01e88ad02a6037c6028bf9170e) (ReplayFast.packedGroup 6 0x30d497f849300061214023823101fa1144048927b27d61dc4167942121fa268c0cd901c812301f4005868302a208640ae88dd177e2ef45c688850199022601e8553003201f400882290422019404484930d2a03f4345800b0312235a044c03d0aa6006403e8011045201940b286390066034c29d8b3716522cac591868908c2139c0a7821911ba221429a8537023a1e1c0058b1f0d1649ec988952705720df406c8415066242ba032c29703c2002c345927b0d2a2cb2008c089007a154c00880d90066006403e80d30a76019415c809d025202147ff40658066022401e80110f7a154c06c80d3090e006403e821100ca12149b6841101224c141888e5527b63334a33813d1ffe4304855826b032a187c9b891948123084407e80b7213501960198089007a00443de855301b2432406990bd003201f4108853b08ca118c07e806521360f541728091107e2e2a008c089007a154c00c807d01a619a422092ff000600442438485021e38841e4845124f6046a044c03d0aa6034c044800301c90226988803d0aa60064a50807d0a7602240608a690231022601e8553003201f429d8129010a52840698088816f03dc1ea4061902a0182019c0b7024200ca08cc119180e2edc59b8c2303ea2f2a060c0c11651046634480910256063c5958bab02323012095cb1f173e04645c5412996c22d8c5b78b59075e0582090c0d31e821f0c09040f7909e169a048cbbf031e2e32044cfed012202146038b3717960f5c02180888123010c4278215179100ce01e80b7186a154c00c807d01a614ec1908135010a00cc07b8fed0122053c1eb812904520ae458e8b2b0706139c18e821e81ef034c05b803d0aa630d419080f708c64db409b40f78032034c105409187722c8a019c03d0aa6006403e8135010a02dc61a8b29045204ac07b811507be00cc4628090825700f42a9801900fa02dc61a8b29045204d4042832101a63fb45de814f07ae04a6021817c8067246c4668b7b016e30d459481150b0200cc0958128826b00f42a98b61007a02dc61a8107826a2d5a00cc03d0032154c0b581070f86206c1908137909e04a209ac0bf163504a65fc8b35017e2e1a083c0d3090e0fd4072401981a6121c1fa801901cb1f0c17b401981a600f4243801907e60fd40b585530422036465380e501e63b0c08390051ff240041438d9f2005041e083909f1b3e3852083c28f052a433c6cf909c81e7034c24383f31a6a089c07e881501ea429a072c03d01a6121c1fa816b0f7a154c06c801901ca03cc7ff900904260b947fe81c51ff6041c5c58bb7109e34d45da4107890e00641fa8ca7200240241f9835106d2212c805900d102a089c71a40f381a600f4243816b0aa603641fa87bd194e039407990c921760b9414a8b591a6a3b0a079c0d3007a121c0b5855301b20fd465380e504261f0c40d8ec3051e0a548679371216d039685e8213217207340d590e281bb199c27e40cd8d0603a4273832481930ddca6282e881832fbc5d48b93042e2fe205cc56304fa0792052c14d00f902863de87c325c1024602181c081131a1c114814f18da4ee2040c4710c9101e60698c8480c7198c2cf85910b3a0e32001c03d00c6320403e8bfb180e000c97f8139181e195c273804116aa19a41328bcb029e01e4a8a853b047615642498ba080f3002c0c4881501ea3bdc115406380c6124c040406384ca000c03c8041011200f4640807d0cd2213c5fc8b531792021c0a795150a76018a044cc07109e301403ccc8b090e012606980808007000c0a580d3090e322c032804900d70bbc6034049807a034c2438c8b07924bfc09c806b1846303c0248b6e80d71e1c178406597de0f9c5fd4003807a4bfc09c849301ce02840d1800317de1ddc5fd4003807a320403e80e7186a02dc97f810f0005018e273823b05da2e7a01dc03d190201f401d822f11722f4c5ae8157179e00f42238999016e093c0878c8100fa19a403186a68007057c00140638a76000a024c7e5007a093c640807d013a109c042807b20da0e1483d403b805200b61808b42800718240428002805300f401d80290aa61fec020810880530104014803d00c619a40b74029807a00a41278129048e111c4cc807d008201ac016804900ca022405c82ad019201e46e680df2aa202448f3903d03420812048c365207e47848c9828f16b62dbc1d7839f074e47f203cc0b900d60104060807901220d9488291e105c22d64147903e8123010404791e681130194024802d00d600a41278135048e111c4cc866900fa01040f480e505ea035c56691e71e0240f405681b91a6d0196024802d00d600a41278135048e111c4cc866900fa01040f4825f01ca0bd452280d7159a06cc9a280ad083a1752024c029048e0dc2016c029049e04d40948247088e26643468041009202441a080c9014a05dc01484471332093c0948041026a091c02480910682097c18d806b005a01f2030c0f5001101260208254805300a4079806100fa010401e866900d6019400a80cd2a420124008822507fe0de402091e706820bf43b38ec280cb00f40358669005203cc030807d008203741fb802d1a4e0bd4a0d8271044a0194a109308805b00f40208373017209cc0d282c923cd00a60798061008200a401e802d16ba022407280b916b20c9c0738b6f2942214c5b640e5998e)))) (q (q (ReplayFast.packedGroup 6 0x4c9c1811f0d8212b42ca804e812f3e9c3758096835304f40cd807c81b741e4375870d0352036c25841a9820e1bac720800d1dda4e340b08013096605740ec8507026904460889396833746f4904819b20f106760ce81a904cd059e10c8a08808708cc392402382ce010c131802325f20a8411392de8047011c02194691dda05842ac8a4b0046519c0f787c925be3a2c189807b172d059e021909328e2059a131c1b50011010e021826284cf46fc79b918084c70644131809d2125098e977826b25be048c8c381a70011097e16082f3054209d496942599c4e472212bc35b02be164412342559bde01ec6f84117822e11dc08c424f93220422124c16106b615a4123c64d024f10540934241a332465c1259194847b32bc4278cb084771d742a88670846315b430e4219802a4ca20e3c1c717b505f617c80f502fa0862115cabf02fd089e9c58175047d0896158804680e305841ad8070843f200458b414d829a0b6a10cc80101b9085e08e8b62842b1f2416c405980b2019c17d41d7969600440ee410382060a5414390588203040458c40dd83ae2d5201ec0dd007903c6078803c80cb019401e40f381e600f2105d36900790816880803c814f029c01e406380c600f20b5c16b0079080e152803c83b3076401e41bb837600f20d8c1b10079021e043803c8043008401e400f801e00f20fac269007905960b2803c835f06bc01e40bd817a00f201cc0390079013e027803c83e30cc401e415382a600f20f2d5150079077ea59803c838b093c01e41c383be00f20e0ccfb007906e6397803c836f4bfc01e41b39e7600f201bc0370079026e04d803c835727e401e41a5903600f20d1d4a10079068661a803c833f529401e417da64200f20bccdcd007905de993803c82eb4ea401e416f844a00f20b0c68b0079057e34e803c82bb184401e414b8c2e00f209ec615007904e6353803c826f1a9401e41358d4200f2092c69f0079041e332803c820b1c34a338391062502a60238089020e0ca4049c0bf1649015e01e81bb015202c405780fd1a02024c02b8e411e2a069c7644093807a03f4233868d189634040c8809280af00f4006812529ce119c3468c4b1e76064408583ad085210fc23e826300ae0414331864d14f2164419e835d01120abc85881a7200d041601e80570082206c0c8877106fa00f4233868d18963cec40d9169231240a414a8104824f1c9420e88350f92049a095c0d3019d049e24280ce82434c44067803d29421c9202ac055008d045e0cf811702f24a7208cc305208e483c1359206822f067c0bc82b320c5040e829828f246101560af80e680a301ec023403381ee0154019927b0aae15743388051020500ce0ba8033007a18540b594b3057a029c0ed832b04ce203c0a29382806705d4019803c81ff0ed454e40f7a9e600f2028c05107e603fc2434055807a49ec07b83f100a903de07b861527b903de30a81750549037622480dc8093213c0f8804701a6012407b811708ce2a84460808906fa4fac4ec4117909e012407b807d08762d545e58249181d03de03e803d008e03dc5aa801104524ea4005860102a22f2c49e88db118e045c5b740f7807a198c069868d08ce2a8404d8485118249ec044853b082a29c405f849f176d012601e832307ea03dc0088b55176e1ed4765800b00922f2a07bc03d06460fd435486150c2e002c5e58bb700930c5c607404797f6011c5d480f7179e000c594811b168e00f4427885517f2039c4c894a101a62fc45bd8fed086e2ef4124807d07ea0c8a023c04701ee2f3a023c04700fa046408d8b4717f620fc024411982362d1c01e804700fa08a4594866917f6046442a95150022039a08cc11b168e00f4023807d04522ca45fd808700932ef4427846300922fe2023c11b168e00f40238bf10c2e2fec08c800b109e2fe4aac86a9177a00441a683cf17de049c0734119807a2fec1138118808f04845de955907e6011c5fc412182422fe44278bfa824300f4113816b00160c5c594411b97f603dc5e7803d02a604664278bf881ef21645fd40f181a6210479d40e590022dba040c487010203361978bce81870b5c04440c1844e00f2044c05f01122dda02fc01900160b145c38b8900be01262218049090902de93d803c80bf2e242338b3b007a1a2c4278855170e039c00881de803302245bb801916e6017c5bf8b8904ca02dc5ba846508ce2dc459d80f116ad02de00c8b7300922302048c0d30909017e0448b7700322dcc4c880b68033024457e805f163a00f41628b872ab2054c5ba8b8916760c5c42a8b7f01ce185c00c86a88123024405bc2c5170d024601e803702a62e2459d809110aa2c740738895186a4bfc008952106463aec4cd86a8812310cc01e80c3109e2cec0a98b86811321645c44047864608b2019c6150549006e00d9346802300f42a9801900fa08440198047002230d4249800307aa0224043868b24f600bc07b4089977e03a45c640118066011c06f803d0aa6006403e80110452034c3cf8b1f2a4e1ef42d94033807a154c00c807d002208a401980d30a76118c1328f41090a4db42208b3516522cac59083a91639011e01e8553003201f400882290a76011c59b8b2916562c8c344846109ce053c10c88dd110a14dc3c38b1f1a6a0b2a023c089002200f42a9801900fa034c108853b0882) (ReplayFast.packedGroup 6 0x6cc111846b07fa023c046400f8052057400580630296027439282b701a62a8400780c50032329c06c804280bb018c02d814b02ba2dbc0428081166e08d41148bdd16aa054c611805d012e04545db800f0459025e0a5809d02ba0adc815405d836605245b783eb010a057400585ed021e06f4461898300ba301a040cb6f07d602140ae800b00c6016c2f6802911722d545db822f02a22f740db810f0b4206f401b88c9184627341a2406380b6052c0ae800b085e087c031802901022d541178bdd0882118c048872481030574175406382ba002c039805b046a018c4008bdc80e7200459b406380b60574005806306b620040a9800b184608b404d8aa1018a14ec60380190642046c273881d13ad018e4008b3704522d5202dc14b02ba016c031800900160394042821e80c7057415b405b82ba016c15b800880b70574392800b02ba052c04e805b00e60014191806307f6118c0488f41088203647ff8801064101ce132806080b705740a5809d000a016c0408073049d02061ff83dd207d016e0af805a80e7052c04e815d001601cc82287bd1dda412c821884b023a301a039c35b0a7604e2031c15d0466016e8228eed00ad01260428196800b00140ae859d009200dc005859f036e052c169809d06b604e4075805b0c3e08fc55f81e302a2018c04282170685018e816903104520b7202dc04902ba052c2ce80050e4a034c01b800b05a60274255872329961c2438787cb1e7a271443980191d8602143b5881d0087403482b82af20d50016021815d0b3a01242cf814b013a4cc40398005087a02442ac400582960274024815d05a6167401b859f036e016c9988073000a057c2c8835b00c6156406980111e8202442088413048e02040d9803507660d7c0588d550375020606c81fd03262afc30f40058646120c21f876d0e860012039c2d308c6119c749808080b7052c0ae804905a6167c04e805b00e6118c233808187f606240b94073a662057c2cf8049036e16441ad855901a63d0404880d90826091c0b3806b9b920222031c3fb0646156202dd33102ba01242cf812d00c1012602480cf02be16442ce835b0fb608144218a0908260054994824680930574005859f0b3a052c04e835b0dd61c8ca65870f00b64cc430f806b00c60f7402480cf1086103c20683bf085d01ae1ad83fd037e15f404d8abe80b71c942ce8671019d015e1a5824b0542410a025c3ff03320d9a024c6eb292e532c19b4017828e394a003c10702710016002800703ce005c9c581072936012c024401780ae001c00b827504ee4bd40ae800b023a00140f387992306052c90c81a71615015e00b8005000e079c973829d067e1e640a5917f2422069c028c2d309fd005e002907f000e421c137833f03ce005c025949b02ba0eac005811d00d5005e00b8107000e01265468138802f001400381e720fe421c137833f0f3206c430f938b009605740059007002600540c8902920920914085813303e6391c59b83b70b5d0036119812502be04f40a584ad095e1b143618015002e13ac2b98246800f0144002805b04a20cf4006813d0296002c39282330f92015c23b8049040a06946e1817d000d0126023816b00d20474967808100f62f4c6068049165901a66028bd116560c8c024c3f30091015e950826b254d0036392805b000a094419e8051046601f404281a700ae08cc023807d024a003403480cf250600ac173807b22f501a63e48233024e04940d28323002218740f180990366119c01a8d010baa4dc40ff4057846601f43e487bd02ba065c0d283230022078c0d98467006a01cc9b884850822355468080fb22c6015c519405b8086016c002805105064cc40cf87c901c2030a02dc05b0322010c0d8405b824e1e640af86eb001a144400b8013008606c49c582450216095c0ae818b0b464dc455f83b1016607fc68040518086001402882510dd6423c83f938b2996001c0dc85b9001501463928051024a001483f823300fa06c40ef814b20f2002c023811d00f62ff2028c72500b60144915947b212a168c83387ab209211dc002907f00d21c3c9b89453040a033c0d980838022078a034d059020601a439a405ba09241d423a87250646066410581c680a351ec824810b0b46419c23b824526e24164814909505c60144803817703e62c9458f8d5508ca0c1a028c00520fe042c2d19067048a4dc482c909500a2040c69f823906d6425a028d04908ee01a41ab403f823a511a002ceed02c21c341c89471007e00340bc80b7000a014409b832d020e0a44023855900f6075a028ceed016e51c4386839102f24e3400e8161024a17343928247046613ac02386d30d8601ec0188b4b0022033a002ceed016e05842db9471271a519c386803f05b204e42eb81ab028e0cb408380071a62014415092892382460c1cf808305161c8c376800480a3412401f908703ee423c262903500a2406c278872502561f2a028c0df042605e40288b4a807f00fc02d8097001a3bb49c68013293607642838174807f016c021870d072244dca3891bd01b64b5419c81ab02f248240cd803e80b7025c06d800d28ce013c9428eed271a51c405e805b25aa06a419c405b80b615643d087c901424a841478a4d06ae0aa42398d27257a43a491582af24b502f68de917b032a029c03e404f847e058408880bd002a)) (q (ReplayFast.packedGroup 6 0x125c36986cb0e6e204c23483b5063100de72a802f00060034119807d006e00fc063944b0776292c3e48312807f39540098003001a00fc1db944a807f08cc01f86430ade292c3e187c900aa0c4c07f8094806f00bc0068233045500160178233001a4e2c091861f000a02dc115402f801a0272001c03700060044016c0cf0f864a0a001c037167a2d54119802d1692003403e80d3000606842208487090a2cfc1e4846316820d3411b800b02c202dc0178074806f08cc01b8047008a013c00883d500a2169c429853b171e063c5e8405183462164064404f808a08cc023800d00fa2cf458c804f1686114c02881a30112398c23c4051809e030401b404f808a078c11980471632197c5a484e70a76068c0d281fd0a323a72022c233001a029400881e30f86069201bc0fd0466003401b80a500222cf45a481e316aa051c0d180510f0e07f43de90a4806f00dc07e8233008a426c06a938c808b3a041198e83009e441c0338046806f00340228059029a00da02cc233002207f40d181e2806f00dc07e800d0466442402c8081001501668848059201e09dc9c5815d22190166210815d00e1011601b80fd001a08cc03e804500b2035409880ed1d7e1b0c10e825704920bfc005829720310166006807d21363fe40428018808b08cc006875b008a426c25880a50dea0564041403780b203f4119800d00d20294069801103c6051c0288037213d01a684d9109220e1d6c135900e80b303f4119800d008e01640a6806880b308cc008807903f900de07e803700b201e60d18233001a011c0348083014901a6883806789f21f0c88740598466003429d81fd008e00440338383029a0c8418f818f16f900de07e800d21464284135809d1ff100c60a88155047900360068031001609fc01880591dda1f243e182f9046600dc067846f00f201a440a80f5056900de0a381a30416036472882d7006d01be05d80d9053e09741f2839680cf024c5bb4059801a0b6202ac06700b21c3c10a83128063058409e80ef006100fe0b085e324d21792018c031016e4e2a01bc53f011100c609e8031040607241918161006707040674031827a00c40198169035d00c609e80f702d61f243de87c3046600c4a339469271a51c408280d505a2029c0ed8239028a0fd416b8cc7040d00c609e835b0ad216ac019816103de1f543858812801b00341198096801b015409e814b032206c4776800d06460fd42f481cd006e06cc04193eb0535003609e800b1dda06440d8800d00aa05f40678031056e097a018c1471ca604f40058eed032206c417c814b02be1f0c0189365040a1b4c20684130fba4ef401f8183016500fe0e8804703ba037408e84e700f6195c4188f970171003609e8eed00de04f4054800b029602640928233001a083401f8f0a8133052c04b8e9902b60814050409780aa052c0838097013102a602a814b097e02649c5406f827a01bc03c806081030474358406f80aa015c119806f027a1f0c0a58061019e0fc405e405780ae0d3a037c13d0016052c3e187c900de0474a238205041617a2037c14b23ee480c36380cc80ab04f402a91a1029608cc210815f03aa0c8c00581cb05f201bc111808101ba011c0ee81d11062139c32b807b023a4ae47cb8827017102060e5805502be01bc11180c3027a46840a5823308420754191800b05f202a40d187c3040a082ca6f860f00122004190808080df01543e18055024a0754206936500dd020606e80090102430206dd365019d035e0d180ce818704f402a823305f20b1a060c54903f5015602a80a983aa01be19180ce80ab04f40ea83230016072c17c814b028e068c09c91a101d6074c106806300de082c02a81ed0fba02a402380dd03a2077441884e7023a195c03d8fb5017102a606c920d0482430c2df87c50e1602a4956406380c6089401c406f829601bc3e280bd8bd20812037c147029604e409e81d50646072c05e82b7028e0f0c2f3806f26ca210c3ab94df0fee0d641e08469050102f609e81571262018204cc13d0016028404c817d1002201403c8bca8133026409e8eec813308cc04c813d0296033c06980790646205476183f504be4fac9b5948d0e1e1daa050c13d00c201e40674099829614c40a58233020e025e0e98138807300e442c8b4917a2054c1774055851a082a01cc211007201540238b2b0086034c17781470eea014401b8443011202fc04882292a4e121c03e8b9507ea24bc079820f02762d8a048cb2b05de00dc3ee81470eea022412d88cb119e4c5448e8d2501222efc0a7893d00fa0304005409181a601e47f6807d16c6086c5d540398a760cb40f2803880830cb40f240398a7600e403e805500860104043c4410122118c5a48087177d00e601c82f8811b0d8c06b8176810316fc08e82552329018e1128c0680bb119c0c4405b801e1872028ceef0eea036200ccb3904522c6a007c14b00a2018c02d814b013a057402e800f003202040a688b907fe0f7415b90768103016c02e800f029605740468081006e110c3f7885501ce0c8c0b68090811b213c02e408196a608a459a808708821c945e48463012100660428b39045e08a45ae8b1b036e168401b80b4801f017400780850092054c05a400f80ba0574031814b013a0064007815d056e0574005814b013a1314841811d008721645e8401981d6) (q (ReplayFast.packedGroup 6 0x539c005809b06b6230401484870792193c0628047154201f402f808b00460df416580bf055617dc06840098012034c00c8021004e00b49b6402780120084001801901a6009c2208485005b118c030402781a6003c00680611fda05040e7402180320014000800d02c207d40e1807d013a089482281e3010a04a200cc00901a6121c001800f000200340088019036e008402084410016526424284630066205401880fd005a0f5487f881d21f900660088003001e03f40068027020e01f404e853103c600641148037010a040459a87e5203900b640080fd109e00c40fd90fe804f00040f2802f000500460018001028e0042004c003001e0034004814d019e2254485871b00763882004c02d01fa001400080cf028e068c0f283410016009c12c8008805b00e466381a3000a3a1407e8001005a0894885402d81d2128a013d1ed220614b48f9400981fa002401a9102804b011402b402380be058c18e8ec2802b008c1e48025001a005458b83230085005601283c90646213c0118025000200340138043002a3132012c0e710aa009458b83eb16dd009e23783e910b2009c58b402380460b0c011882710460f2401282d307d60f6c1f1802d08c654ac089885510ba00fc0a982651b1500fe42a802505a6002c63c88550936338c64f89910d0605440248d04805b2f1c42a8bca804720ac011804d009e051c000803f005e00b403192e4809f370c3384023801a01340288023009e01f2011c823009a0144011404d809a01461e48322809b003418a83e902e20132011c1910046013e69983dc804700fc01191a1033a0022011c02f0045010e0c8808f009e04240a38161008604e2027c161009a213c1f183e90002013c0e18d6e809f00040b08335027101361f48bdc8093050c2e2404380020b0a01fc00b023a001201cc72500061c940838001002100de1148b2c806b20041ea4033876201741fe402f804a016a016c7170bae058409a4011804a003c008402b86b6003c09a4027801a0b0a012c00d0e49007e0078002800b0014603401183ca1872002c011000a03ac0008139028e511a008c001003e05d4002800301a603140a981b308ce539c01c85db118200444018bbe803f0014000804301a603140a9809b08ce00e4005835b1182200400880f1102900463b893eb25f90016000800d000a01f408381e5001a001403e8107000600041698011288e316c11d8138800b2d2400285df10b22f440488eef05dd00560a381e4802300340028c2700fa000c2f68c5d05a6213c2b1897318c207e46998c46800b0014006807d112a008418a4005800201b40218041010d000e16c800180020034119807d00920012000c011024e000411980d3090e06cc01a8467000612141af80b1082206ec9b88d5480230004008801501a623ea008c00101d607040938011001a08cc03e800503d604dc0b281f106b61dc41be93eb22b606d48c2401180520002002c00100521f240028011002b000407580328023000407581eb001a04940088247002a007c110800f0219007e092800101d607ac0088247000a003400a804f000203ac119807d005e003c30e810d29ce15341fe8d01027e05ca00ac56f0ad61872008c23300220014000816f024a1f0c06d4005800208cc01a8467090a10540028003002300940c14005808e119c242841511822a8406c80eb03d6003403e813702ca0d6c0f8837d013a409c7fd81e1059a0192001c001036607ac00681250baa016a000c0030002004469a81e2800300540138001000a00bc006832d029a0462000c7c3003e0004006802b019d009e00194670f920c3200fc01f06b6005409b401f802a001401781610f923bb408b8156802b003c00a800d005a0534092815f024e000400182330c3a038c1bf813f1caa013452587c30f9200fa00ac00d005a053400a8001000608cc3259387001e038c1198a4b0f861f241898af5007d005600e80150e36033a00ac001001a34c4136801e800300bc006823300fa00540af8125004e014405582470002007427580258d861b2c3914001802a057c0138125005e0034119807d00a202ac1239387006e00940a6800100061f2452587c306260a1401f4051804e0034012814d002a04940af8001000608cc3e48a4b0f86093473e8247270e0c4c6e888ab007f0aec0354027801a0054007861d0ade04340018015001a00bc007861d0b9e013c000823300fa05cc1fe83ff04f200fc013404f8ae208c201fc0030546191c093800d094a0ffc22480ce806f0094001823301b20cec52587c300dd009600a812502be049c000802f001a08cc03e81e9011a08240e2801d004a02b432682a70ba2061a00ac7c9000600bc00a87bd001a08cc126803701f24f6c0c280af08d20c441d980ca806f0054001802f0f7a08cc1218312802b00bc119817e800300bc119800102fe00340008e55005e000c119807d031a29bc3e4830a800339540098015000608cc006815f024a00fc01b944b0ba211a43e4812f048e07a400083a101b1011601d80a4806f00fc0af8127006e3954002802f00060034119807d02e601143e48469001a01f40558013061208042f583ff04f611ec2b781c501b20a241308052808b00341fe403f801a016a01bce55002a00bc001800d006e016c092815f001a08cc03e85cf0bb605cc055824709d6) (ReplayFast.packedGroup 4 0x1c9400480032622000c00680d30002002423281ac8003000c0698fed003e000c0028eef0ee200042908009092600340a0808906fa4fac045916b06a2094c05a4005803e002400184650926034c0068007008e00140d98aa102a6121c15c81ad29ce0edc044877127d605041be800b231a42cc05f8072800b001c02380090006124c00f80d3001a0014044800f1fda05041be80110ee24fac85980bf0595003e004800308ca034c00681ac800b001c00480030926003400240078012000c232849301a6036406a829f268e2a8400d80a30e2a50241874005a68e006c1ce83fa8007000c006809d000a0004007802f02c2004c00a814d000e015a00ac013005e0584007800d013a0004a7383fd011e027c003c0072715004e0178161001217642a6938d000a00340a6946701ae027400e801300ee005c2c68196800b002400c8121002a0cb475e800105b24e3400a800f06c20014112800d013a01f40148001004a012a00cc44f019d005e0178009001a0ff41ff817b00fe09e200ac895019d00260018001001203ac015801500724e2a00ac019002a1c343918017019d0056017800d013a005400c80090002027c1fe83ff08d6060464d8edd06662034385803d019d00660048153001a00040698467035a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36644 : (runProg 6 (evenMask 217) (s36644,get4 s36644 0) p36644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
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
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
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
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h52 h60 h64 h72 h80 h84 h100 h103 h116 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3005 60),Z6717,(R u1 Z3 1)⟩,⟨Z696,(R (R Z4003 u8 8) u72 72),(R Z7442 u80 80),Z696⟩,⟨(R u29 Z1468 29),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2252 60),(R Z5856 u127 127),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z141,Z3328,Z6853,Z141⟩,⟨(R Z985 u84 84),Z4387,Z7576,(R Z985 u84 84)⟩,⟨(R Z1654 u128 128),(R Z5105 u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2394 45),(R Z6110 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3530,(R Z7068 u80 80),(R Z352 u103 103)⟩,⟨Z1182,(R (R Z4738 u8 8) u72 72),Z7830,Z1182⟩,⟨Z1948,(R (R Z5392 u84 84) u103 103),Z1948,Z1948⟩,⟨(R u49 Z2588 49),(R Z6304 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z557,Z3715,Z7263,Z557⟩,⟨Z1347,(R (R Z4807 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2152,Z5618,Z2152,Z2152⟩,⟨Z2803,Z6484,Z2803,Z2803⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 (R u60 Z3058 60) 64),(R Z6749 u80 80),(R u65 Z26 65)⟩,⟨(R Z772 u80 80),Z4051,(R Z7471 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z4900 u8 8) u72 72) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2294 u100 100) u124 124),Z5974,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3376,Z6891,(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z4534,Z7647,(R u93 Z1076 93)⟩,⟨Z1730,(R Z5212 u100 100),Z1730,Z1730⟩,⟨(R Z2482 u128 128),Z6142,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z481,Z3570,Z7091,Z481⟩,⟨Z1205,(R (R Z4755 u8 8) u72 72),Z1205,Z1205⟩,⟨Z1973,Z5457,Z1973,Z1973⟩,⟨(R u116 (R (R Z2677 u84 84) u100 100) 116),(R Z6344 u80 80),(R u116 (R (R Z2677 u84 84) u100 100) 116),(R u116 (R (R Z2677 u84 84) u100 100) 116)⟩⟩,⟨⟨Z573,Z3759,Z7307,Z573⟩,⟨Z1381,(R (R (R Z4825 u8 8) u72 72) u127 127),Z1381,Z1381⟩,⟨Z2178,(R Z5697 u127 127),Z2178,Z2178⟩,⟨Z2840,Z6542,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3205 u128 128),(R Z6783 u80 80),(R u65 Z63 65)⟩,⟨(R Z802 u8 8),Z4163,Z7507,(R Z802 u8 8)⟩,⟨(R u93 Z1529 93),(R Z4978 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2321 109),Z6012,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3430,(R Z6937 u80 80),(R Z268 u8 8)⟩,⟨Z1124,Z4595,Z7703,Z1124⟩,⟨Z1791,(R Z5302 u127 127),Z1791,Z1791⟩,⟨(R u113 Z2506 113),Z6200,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z508,Z3620,Z7168,Z508⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4772 u8 8) u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2033,(R Z5508 u127 127),Z2033,Z2033⟩,⟨Z2749,Z6406,Z2749,Z2749⟩⟩,⟨⟨Z591,Z3841,Z7372,Z591⟩,⟨Z1409,(R (R Z4842 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2210,(R Z5754 u100 100),Z2210,Z2210⟩,⟨Z2876,Z6584,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 (R u60 Z3277 60) 64),Z6819,(R u1 Z100 1)⟩,⟨Z929,(R Z4251 u127 127),Z7534,Z929⟩,⟨(R u29 Z1569 29),(R Z5034 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2339 45),Z6068,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z314,Z3467,Z6973,Z314⟩,⟨Z1154,(R (R Z4648 u103 103) u127 127),Z7759,Z1154⟩,⟨(R Z1839 u52 52),(R Z5350 u84 84),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u49 Z2530 49),Z6254,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z534,Z3671,Z7205,Z534⟩,⟨Z1318,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1318,Z1318⟩,⟨Z2083,(R Z5561 u103 103),Z2083,Z2083⟩,⟨Z2776,Z6444,Z2776,Z2776⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3882,(R Z7412 u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1428 60),(R (R (R (R Z4860 u8 8) u72 72) u100 100) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2236,(R Z5781 u100 100),Z2236,Z2236⟩,⟨(R u60 Z2949 60),Z6634,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3018,Z6727,(R u1 Z7 1)⟩,⟨(R Z719 u80 80),(R (R Z4016 u8 8) u72 72),(R Z7448 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z4884 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2258 60),(R Z5871 u127 127),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R Z163 u8 8),Z3339,Z6859,(R Z163 u8 8)⟩,⟨Z991,Z4399,Z7607,Z991⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5150 u100 100),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u45 Z2398 45),Z6120,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3540,(R Z7073 u80 80),(R u65 Z440 65)⟩,⟨Z1187,(R (R Z4742 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1953,(R (R Z5414 u84 84) u127 127),Z1953,Z1953⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z6312 u80 80),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z561,Z3721,Z7284,Z561⟩,⟨Z1354,(R (R (R Z4812 u8 8) u72 72) u127 127),Z1354,Z1354⟩,⟨Z2158,(R Z5649 u127 127),Z2158,Z2158⟩,⟨Z2809,Z6496,Z2809,Z2809⟩⟩⟩,⟨⟨⟨Z35,(R u60 Z3068 60),Z6759,Z35⟩,⟨Z778,Z4099,(R Z7486 u80 80),Z778⟩,⟨(R u93 Z1499 93),(R Z4920 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2302 45),Z5984,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3385,Z6901,(R u65 Z221 65)⟩,⟨Z1095,(R Z4555 u100 100),Z7657,Z1095⟩,⟨Z1737,Z5247,Z1737,Z1737⟩,⟨(R (R Z2486 u80 80) u128 128),Z6154,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z491,Z3577,Z7100,Z491⟩,⟨Z1212,(R (R Z4759 u8 8) u72 72),Z1212,Z1212⟩,⟨Z1983,(R Z5466 u100 100),Z1983,Z1983⟩,⟨Z2681,Z6356,Z2681,Z2681⟩⟩,⟨⟨Z577,Z3773,Z7311,Z577⟩,⟨Z1385,(R (R Z4829 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2182,(R (R Z5716 u100 100) u127 127),Z2182,Z2182⟩,⟨(R u64 Z2848 64),Z6554,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3209,(R Z6788 u80 80),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4183,Z7512,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),Z4991,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),Z6022,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z281,Z3439,(R Z6942 u80 80),Z281⟩,⟨Z1133,Z4615,Z7715,Z1133⟩,⟨(R Z1815 u100 100),(R (R Z5317 u84 84) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2510 113),Z6216,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z512,Z3637,Z7177,Z512⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z4776 u8 8) u72 72) u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2041,(R Z5531 u127 127),Z2041,Z2041⟩,⟨Z2756,Z6414,Z2756,Z2756⟩⟩,⟨⟨Z599,Z3860,Z7393,Z599⟩,⟨Z1413,(R (R Z4847 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2214,(R (R Z5760 u100 100) u127 127),Z2214,Z2214⟩,⟨(R u116 Z2885 116),Z6592,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 (R u60 Z3282 60) 64),Z6826,(R u1 Z104 1)⟩,⟨(R Z933 u84 84),Z4314,Z7539,(R Z933 u84 84)⟩,⟨(R u93 Z1590 93),Z5042,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z6074,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z320,Z3488,Z6996,Z320⟩,⟨Z1165,Z4668,Z7773,Z1165⟩,⟨Z1894,(R Z5357 u84 84),Z1894,Z1894⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6262,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z542,Z3677,Z7210,Z542⟩,⟨Z1327,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1327,Z1327⟩,⟨(R u109 Z2110 109),(R Z5580 u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2782,Z6456,Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3886,(R Z7424 u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1432 60),(R (R (R Z4864 u8 8) u72 72) u100 100),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2240,(R (R Z5788 u100 100) u127 127),Z2240,Z2240⟩,⟨(R u60 Z2962 60),Z6681,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3046 u124 124) u127 127),Z6734,(R u1 Z18 1)⟩,⟨Z724,(R (R Z4025 u8 8) u72 72),(R Z7456 u80 80),Z724⟩,⟨(R u93 Z1486 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2269,Z5956,Z2269,Z2269⟩⟩,⟨⟨(R Z167 u8 8),Z3353,Z6866,(R Z167 u8 8)⟩,⟨Z997,Z4447,Z7625,Z997⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5171 u103 103) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,Z6128,Z2435,Z2435⟩⟩,⟨⟨Z460,Z3546,(R Z7080 u80 80),Z460⟩,⟨Z1196,(R (R Z4746 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1961,(R Z5423 u103 103),Z1961,Z1961⟩,⟨(R u113 Z2612 113),(R Z6320 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z565,Z3733,(R Z7295 u80 80),Z565⟩,⟨Z1359,(R (R (R Z4816 u8 8) u72 72) u100 100),Z1359,Z1359⟩,⟨Z2164,Z5656,Z2164,Z2164⟩,⟨Z2817,Z6514,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u45 (R u29 Z3121 29) 45),Z6771,(R u1 Z39 1)⟩,⟨Z784,Z4131,Z7496,Z784⟩,⟨(R u29 Z1505 29),(R Z4936 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),Z5992,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3412,Z6912,(R u65 Z233 65)⟩,⟨Z1108,(R Z4563 u100 100),Z7669,Z1108⟩,⟨(R Z1761 u100 100),(R Z5257 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2492 49),Z6170,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z498,Z3586,Z7125,Z498⟩,⟨(R Z1224 u8 8),(R (R Z4763 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1996,(R Z5473 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2714 113),Z6368,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z581,Z3816,Z7318,Z581⟩,⟨Z1392,(R (R Z4833 u8 8) u72 72),Z1392,Z1392⟩,⟨Z2186,(R Z5737 u127 127),Z2186,Z2186⟩,⟨(R u64 Z2855 64),Z6562,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z3267 64),Z6798,(R u65 Z71 65)⟩,⟨Z883,Z4207,Z7519,Z883⟩,⟨Z1553,(R Z5014 u100 100),Z1553,Z1553⟩,⟨(R u45 Z2330 45),Z6038,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z293,Z3455,Z6947,Z293⟩,⟨Z1140,(R Z4620 u127 127),Z7738,Z1140⟩,⟨Z1822,(R (R Z5332 u84 84) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2514 113),(R Z6236 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z519,Z3644,(R Z7188 u80 80),Z519⟩,⟨Z1278,(R (R Z4780 u8 8) u72 72),Z1278,Z1278⟩,⟨(R Z2056 u8 8),(R (R Z5543 u100 100) u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2762,Z6422,Z2762,Z2762⟩⟩,⟨⟨Z606,Z3868,(R Z7400 u80 80),Z606⟩,⟨Z1418,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1418,Z1418⟩,⟨Z2219,(R (R (R Z5767 u100 100) u103 103) u127 127),Z2219,Z2219⟩,⟨(R u49 Z2902 49),Z6604,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3318,Z6831,(R u65 Z118 65)⟩,⟨Z957,Z4336,Z7544,Z957⟩,⟨Z1623,(R Z5073 u84 84),Z1623,Z1623⟩,⟨(R u109 Z2363 109),Z6088,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z325 u8 8),Z3495,Z7019,(R Z325 u8 8)⟩,⟨Z1170,(R Z4719 u127 127),Z7789,Z1170⟩,⟨Z1931,(R (R (R Z5374 u84 84) u100 100) u103 103),Z1931,Z1931⟩,⟨(R u113 Z2554 113),Z6278,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z546,Z3688,Z7238,Z546⟩,⟨Z1333,(R (R Z4799 u8 8) u72 72),Z1333,Z1333⟩,⟨(R u109 Z2122 109),(R Z5607 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2786,Z6464,Z2786,Z2786⟩⟩,⟨⟨Z671,(R (R Z3979 u8 8) u72 72),(R Z7429 u80 80),Z671⟩,⟨Z1442,(R (R Z4869 u8 8) u72 72),Z1442,Z1442⟩,⟨Z2244,(R (R Z5822 u103 103) u127 127),Z2244,Z2244⟩,⟨(R Z2993 u124 124),Z6690,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3050 u124 124) u127 127),Z6741,(R u65 Z22 65)⟩,⟨Z750,(R (R Z4033 u8 8) u72 72),(R Z7463 u80 80),Z750⟩,⟨(R u93 Z1490 93),(R (R Z4894 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5964,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3366,Z6876,(R (R Z191 u84 84) u100 100)⟩,⟨Z1006,Z4499,Z7636,Z1006⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5199 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u64 Z2455 64),Z6134,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z475,Z3563,Z7085,Z475⟩,⟨Z1200,(R (R Z4751 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1966,Z5437,Z1966,Z1966⟩,⟨(R u113 Z2616 113),(R Z6336 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z569,Z3739,(R Z7299 u80 80),Z569⟩,⟨Z1368,(R (R Z4820 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2173,(R Z5670 u100 100),Z2173,Z2173⟩,⟨(R Z2836 u103 103),Z6534,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 (R u93 Z3151 93) 109),(R Z6779 u80 80),(R u1 Z43 1)⟩,⟨Z793,(R Z4151 u100 100),Z7502,Z793⟩,⟨(R u29 Z1509 29),(R (R Z4942 u84 84) u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2317 109),Z6000,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z255,Z3418,Z6920,Z255⟩,⟨Z1118,(R Z4589 u103 103),Z7688,Z1118⟩,⟨Z1770,(R (R Z5276 u100 100) u127 127),Z1770,Z1770⟩,⟨(R u49 Z2497 49),Z6186,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z504,Z3595,Z7138,Z504⟩,⟨Z1229,(R (R (R Z4768 u8 8) u72 72) u84 84),Z1229,Z1229⟩,⟨Z2003,(R Z5480 u127 127),Z2003,Z2003⟩,⟨Z2731,Z6386,Z2731,Z2731⟩⟩,⟨⟨Z585,Z3824,Z7351,Z585⟩,⟨Z1404,(R (R Z4838 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2197,Z5748,Z2197,Z2197⟩,⟨Z2869,Z6572,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 (R u60 Z3271 60) 64),Z6813,(R u1 Z90 1)⟩,⟨Z907,Z4231,Z7524,Z907⟩,⟨(R u29 Z1565 29),(R Z5028 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2335 45),Z6058,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3462,Z6952,(R Z297 u72 72)⟩,⟨Z1145,(R Z4635 u103 103),Z7746,Z1145⟩,⟨Z1829,(R Z5341 u84 84),Z1829,Z1829⟩,⟨Z2522,Z6246,Z2522,Z2522⟩⟩,⟨⟨Z525,Z3651,(R Z7197 u80 80),Z525⟩,⟨(R u93 Z1293 93),(R (R (R Z4785 u8 8) u72 72) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5549 u100 100),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2772,Z6434,Z2772,Z2772⟩⟩,⟨⟨(R Z614 u80 80),Z3878,(R Z7404 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1422 60),(R (R Z4855 u8 8) u72 72),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2224,(R Z5774 u100 100),Z2224,Z2224⟩,⟨(R u113 Z2928 113),Z6616,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3323,Z6843,(R u65 Z128 65)⟩,⟨Z979,Z4348,Z7550,Z979⟩,⟨Z1627,(R (R Z5087 u84 84) u127 127),Z1627,Z1627⟩,⟨(R u45 Z2383 45),Z6095,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3501,Z7054,(R (R Z348 u72 72) u103 103)⟩,⟨Z1178,(R (R Z4734 u8 8) u72 72),Z7801,Z1178⟩,⟨Z1943,(R (R Z5378 u84 84) u100 100),Z1943,Z1943⟩,⟨(R u113 Z2558 113),(R Z6294 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z551,Z3707,Z7250,Z551⟩,⟨Z1343,(R (R (R Z4803 u8 8) u72 72) u100 100),Z1343,Z1343⟩,⟨Z2144,(R Z5611 u100 100),Z2144,Z2144⟩,⟨Z2796,Z6476,Z2796,Z2796⟩⟩,⟨⟨Z688,(R (R Z3992 u8 8) u72 72),(R Z7437 u80 80),Z688⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z4874 u8 8) u72 72),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2248 60),(R Z5833 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z2998 u124 124),Z6713,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 Z3006 60),Z6718,(R u1 Z4 1)⟩,⟨Z714,(R (R Z4007 u8 8) u72 72),(R Z7444 u80 80),Z714⟩,⟨(R u29 Z1470 29),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2254 60),Z5864,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z155,Z3333,Z6854,Z155⟩,⟨(R Z986 u84 84),Z4388,Z7586,(R Z986 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5117 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2395 45),(R Z6112 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3531,(R Z7070 u80 80),(R u1 Z408 1)⟩,⟨Z1183,(R (R Z4739 u8 8) u72 72),Z7844,Z1183⟩,⟨Z1949,(R Z5401 u84 84),Z1949,Z1949⟩,⟨(R u49 Z2589 49),(R Z6306 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z558,Z3716,Z7267,Z558⟩,⟨Z1348,(R (R Z4808 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2154,Z5633,Z2154,Z2154⟩,⟨Z2804,Z6486,Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 (R u60 Z3059 60) 64),Z6752,(R u65 Z27 65)⟩,⟨(R Z773 u80 80),(R Z4083 u100 100),(R Z7472 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1495 93),(R (R (R Z4903 u8 8) u72 72) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2297 45),Z5978,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3378,Z6892,(R u1 Z200 1)⟩,⟨(R u93 Z1082 93),Z4547,Z7649,(R u93 Z1082 93)⟩,⟨Z1734,Z5213,Z1734,Z1734⟩,⟨(R Z2483 u80 80),Z6144,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z483,Z3572,Z7092,Z483⟩,⟨Z1206,(R (R Z4756 u8 8) u72 72),Z1206,Z1206⟩,⟨Z1974,(R Z5463 u127 127),Z1974,Z1974⟩,⟨(R (R u116 (R (R Z2678 u84 84) u100 100) 116) u124 124),Z6350,(R (R u116 (R (R Z2678 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2678 u84 84) u100 100) 116) u124 124)⟩⟩,⟨⟨Z574,Z3763,Z7308,Z574⟩,⟨Z1382,(R (R Z4826 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2179,(R Z5701 u127 127),Z2179,Z2179⟩,⟨(R u64 Z2842 64),Z6544,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3206 u128 128),(R Z6784 u80 80),(R u65 Z64 65)⟩,⟨(R Z803 u8 8),Z4167,Z7508,(R Z803 u8 8)⟩,⟨(R u93 Z1530 93),Z4980,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),Z6014,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3432,(R Z6938 u80 80),(R Z269 u8 8)⟩,⟨Z1125,Z4599,Z7705,Z1125⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5312 u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2507 113),Z6202,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z509,Z3632,Z7170,Z509⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z4773 u8 8) u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2035,Z5521,Z2035,Z2035⟩,⟨Z2750,Z6408,Z2750,Z2750⟩⟩,⟨⟨Z593,Z3854,Z7373,Z593⟩,⟨Z1410,(R (R Z4843 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2211,(R Z5756 u100 100),Z2211,Z2211⟩,⟨(R u116 Z2878 116),Z6586,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 Z3278 64),Z6820,(R u1 Z101 1)⟩,⟨(R Z930 u84 84),(R Z4258 u84 84),Z7535,(R Z930 u84 84)⟩,⟨(R u93 Z1580 93),(R (R Z5035 u103 103) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2356 109),Z6070,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z315,Z3471,Z6975,Z315⟩,⟨Z1155,Z4651,Z7761,Z1155⟩,⟨(R Z1844 u52 52),(R (R Z5351 u84 84) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u49 Z2531 49),Z6256,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z536,Z3672,Z7206,Z536⟩,⟨Z1321,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1321,Z1321⟩,⟨(R u45 Z2084 45),(R Z5571 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2777,Z6450,Z2777,Z2777⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3883,(R Z7414 u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1429 60),(R (R (R Z4861 u8 8) u72 72) u100 100),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2237,(R (R Z5782 u100 100) u127 127),Z2237,Z2237⟩,⟨Z2953,Z6674,Z2953,Z2953⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3025,Z6728,(R u1 Z8 1)⟩,⟨(R Z720 u80 80),(R (R (R Z4019 u8 8) u72 72) u103 103),(R Z7451 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z4885 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2261 60),Z5919,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R Z164 u8 8),Z3341,Z6860,(R Z164 u8 8)⟩,⟨Z992,Z4415,Z7614,Z992⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5152 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),Z6122,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3542,(R Z7074 u80 80),(R u65 Z446 65)⟩,⟨Z1192,(R (R (R Z4743 u8 8) u72 72) u103 103),Z1192,Z1192⟩,⟨Z1954,(R (R Z5417 u84 84) u127 127),Z1954,Z1954⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6314 u80 80),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z562,Z3722,Z7285,Z562⟩,⟨Z1356,(R (R Z4813 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2159,(R Z5652 u127 127),Z2159,Z2159⟩,⟨Z2810,Z6498,Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u60 Z3071 60) 64),Z6762,(R u1 Z36 1)⟩,⟨Z780,Z4107,Z7492,Z780⟩,⟨Z1500,Z4925,Z1500,Z1500⟩,⟨(R u45 Z2303 45),Z5986,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3386,(R Z6902 u80 80),(R u65 Z226 65)⟩,⟨Z1101,(R (R Z4557 u100 100) u103 103),Z7658,Z1101⟩,⟨Z1755,Z5252,Z1755,Z1755⟩,⟨(R (R Z2487 u80 80) u128 128),Z6156,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z492,Z3578,Z7111,Z492⟩,⟨Z1214,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1214,Z1214⟩,⟨Z1984,(R Z5467 u100 100),Z1984,Z1984⟩,⟨(R u49 Z2682 49),Z6358,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z578,Z3810,Z7312,Z578⟩,⟨Z1388,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1388,Z1388⟩,⟨Z2183,(R Z5717 u103 103),Z2183,Z2183⟩,⟨(R u64 Z2849 64),Z6556,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3216 64),(R Z6789 u80 80),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4194,Z7513,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5004 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),Z6024,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z282,Z3451,(R Z6943 u80 80),Z282⟩,⟨Z1134,Z4616,Z7725,Z1134⟩,⟨(R Z1817 u103 103),(R Z5318 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2511 113),Z6218,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z513,Z3639,Z7179,Z513⟩,⟨Z1254,(R (R Z4777 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2042,Z5535,Z2042,Z2042⟩,⟨Z2757,Z6416,Z2757,Z2757⟩⟩,⟨⟨Z600,Z3861,Z7395,Z600⟩,⟨Z1415,(R (R (R Z4848 u8 8) u72 72) u127 127),Z1415,Z1415⟩,⟨Z2215,(R (R Z5762 u100 100) u103 103),Z2215,Z2215⟩,⟨(R Z2890 u128 128),Z6594,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 (R u60 Z3283 60) 64),Z6827,(R u65 Z115 65)⟩,⟨Z934,Z4316,Z7541,Z934⟩,⟨(R u93 Z1591 93),(R Z5056 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2360 109),Z6075,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3489,Z7002,(R Z321 u8 8)⟩,⟨Z1166,Z4679,Z7774,Z1166⟩,⟨(R Z1920 u103 103),(R (R Z5363 u84 84) u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6264,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z543,Z3680,Z7212,Z543⟩,⟨Z1328,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1328,Z1328⟩,⟨(R u109 Z2115 109),Z5587,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2783,Z6458,Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3892,(R Z7425 u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1433 60),(R (R (R Z4866 u8 8) u72 72) u100 100),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2241,(R Z5792 u103 103),Z2241,Z2241⟩,⟨Z2965,Z6682,Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3047 u124 124) u127 127),Z6735,(R u65 Z19 65)⟩,⟨Z729,(R (R Z4027 u8 8) u72 72),(R Z7457 u80 80),Z729⟩,⟨(R u93 Z1487 93),(R (R Z4890 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2272,Z5958,Z2272,Z2272⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3355,Z6867,(R (R Z188 u72 72) u84 84)⟩,⟨Z1000,Z4455,Z7630,Z1000⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5194 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u64 Z2452 64),Z6130,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z466,Z3547,Z7082,Z466⟩,⟨Z1197,(R (R Z4747 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1962,(R Z5433 u100 100),Z1962,Z1962⟩,⟨(R u113 Z2613 113),(R Z6330 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z566,Z3735,(R Z7296 u80 80),Z566⟩,⟨Z1360,(R (R Z4817 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2166,(R Z5662 u127 127),Z2166,Z2166⟩,⟨Z2820,Z6518,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 (R u29 Z3124 29) 45),Z6772,(R u1 Z40 1)⟩,⟨Z787,Z4138,Z7498,Z787⟩,⟨(R u29 Z1506 29),(R Z4939 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),Z5994,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3413,Z6914,(R u65 Z239 65)⟩,⟨Z1111,(R Z4567 u100 100),Z7671,Z1111⟩,⟨(R Z1762 u100 100),(R Z5260 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2493 49),(R Z6174 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z501,Z3591,Z7128,Z501⟩,⟨(R Z1225 u8 8),(R (R Z4764 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z1998,Z5474,Z1998,Z1998⟩,⟨(R u113 Z2719 113),Z6370,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z582,Z3818,Z7325,Z582⟩,⟨Z1394,(R (R Z4834 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2187,(R Z5742 u127 127),Z2187,Z2187⟩,⟨Z2856,Z6564,Z2856,Z2856⟩⟩⟩,⟨⟨⟨Z87,(R u64 Z3268 64),Z6801,Z87⟩,⟨Z894,(R Z4215 u100 100),Z7520,Z894⟩,⟨(R u29 Z1555 29),(R Z5017 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),Z6046,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3456,Z6949,(R Z294 u72 72)⟩,⟨Z1142,(R Z4623 u103 103),Z7739,Z1142⟩,⟨Z1823,(R Z5334 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2515 113),Z6238,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z520,Z3645,(R Z7191 u80 80),Z520⟩,⟨(R u93 Z1281 93),(R (R Z4782 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2070,(R Z5544 u100 100),Z2070,Z2070⟩,⟨Z2764,Z6424,Z2764,Z2764⟩⟩,⟨⟨Z607,Z3875,(R Z7401 u80 80),Z607⟩,⟨Z1419,(R (R Z4852 u8 8) u72 72),Z1419,Z1419⟩,⟨Z2220,(R Z5770 u100 100),Z2220,Z2220⟩,⟨Z2916,Z6610,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3319,Z6832,(R u65 Z125 65)⟩,⟨Z959,(R Z4338 u103 103),Z7547,Z959⟩,⟨(R u64 Z1624 64),(R Z5079 u84 84),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2364 109),Z6090,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z340,Z3496,Z7020,Z340⟩,⟨Z1172,(R Z4731 u127 127),Z7794,Z1172⟩,⟨Z1936,(R (R Z5375 u84 84) u100 100),Z1936,Z1936⟩,⟨(R u113 Z2555 113),Z6280,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z547,Z3689,Z7239,Z547⟩,⟨Z1335,(R (R Z4800 u8 8) u72 72),Z1335,Z1335⟩,⟨Z2133,(R Z5608 u100 100),Z2133,Z2133⟩,⟨Z2787,Z6466,Z2787,Z2787⟩⟩,⟨⟨Z682,(R (R Z3983 u8 8) u72 72),(R Z7430 u80 80),Z682⟩,⟨Z1445,(R (R Z4870 u8 8) u72 72),Z1445,Z1445⟩,⟨(R u60 Z2245 60),(R (R Z5827 u103 103) u127 127),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2994 u124 124),Z6694,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3051 u127 127),Z6743,(R u65 Z23 65)⟩,⟨Z767,(R (R Z4035 u8 8) u72 72),(R Z7464 u80 80),Z767⟩,⟨(R u93 Z1491 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2291 u124 124),Z5966,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3372,(R Z6886 u80 80),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R u29 Z1044 29),(R Z4515 u100 100),Z7640,(R u29 Z1044 29)⟩,⟨Z1712,(R (R Z5200 u84 84) u103 103),Z1712,Z1712⟩,⟨Z2457,Z6136,Z2457,Z2457⟩⟩,⟨⟨Z477,Z3564,Z7086,Z477⟩,⟨Z1201,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1201,Z1201⟩,⟨Z1969,(R Z5442 u127 127),Z1969,Z1969⟩,⟨(R u113 Z2617 113),(R Z6341 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z570,Z3741,(R Z7300 u80 80),Z570⟩,⟨Z1369,(R (R Z4821 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2175,(R (R Z5671 u100 100) u127 127),Z2175,Z2175⟩,⟨(R (R Z2837 u103 103) u127 127),Z6536,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3158,(R Z6780 u80 80),(R u1 Z44 1)⟩,⟨Z796,Z4155,Z7503,Z796⟩,⟨(R u29 Z1510 29),(R Z4943 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2318 109),Z6002,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z256,Z3422,(R Z6932 u80 80),Z256⟩,⟨Z1119,(R Z4590 u103 103),Z7689,Z1119⟩,⟨Z1787,(R Z5286 u103 103),Z1787,Z1787⟩,⟨(R u49 Z2498 49),Z6190,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z505,Z3596,Z7148,Z505⟩,⟨Z1231,(R (R Z4769 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2030,Z5488,Z2030,Z2030⟩,⟨Z2734,Z6394,Z2734,Z2734⟩⟩,⟨⟨Z588,Z3825,Z7355,Z588⟩,⟨Z1406,(R (R (R Z4839 u8 8) u72 72) u100 100),Z1406,Z1406⟩,⟨Z2198,(R Z5749 u127 127),Z2198,Z2198⟩,⟨Z2870,Z6574,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3272 64),Z6815,(R u1 Z91 1)⟩,⟨Z908,Z4234,Z7526,Z908⟩,⟨(R u29 Z1566 29),(R Z5029 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2336 45),Z6062,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z298,Z3463,Z6956,Z298⟩,⟨Z1146,(R Z4643 u103 103),Z7749,Z1146⟩,⟨Z1831,(R (R Z5342 u84 84) u100 100),Z1831,Z1831⟩,⟨(R u49 Z2527 49),Z6248,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z528,Z3653,(R Z7199 u80 80),Z528⟩,⟨Z1304,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1304,Z1304⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5550 u100 100) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2773,Z6436,Z2773,Z2773⟩⟩,⟨⟨(R Z616 u80 80),Z3879,(R Z7406 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1423 60),(R (R Z4857 u8 8) u72 72),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2225,(R Z5777 u100 100),Z2225,Z2225⟩,⟨Z2942,Z6618,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3325,Z6845,(R u65 Z129 65)⟩,⟨Z980,Z4364,Z7559,Z980⟩,⟨Z1637,Z5089,Z1637,Z1637⟩,⟨(R u45 Z2385 45),Z6102,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3503,Z7061,(R (R Z349 u72 72) u103 103)⟩,⟨Z1179,(R (R (R Z4735 u8 8) u72 72) u84 84),Z7810,Z1179⟩,⟨Z1945,(R (R Z5380 u84 84) u100 100),Z1945,Z1945⟩,⟨Z2575,(R Z6298 u80 80),Z2575,Z2575⟩⟩,⟨⟨Z554,Z3708,Z7252,Z554⟩,⟨Z1344,(R (R Z4804 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2145,(R Z5612 u100 100),Z2145,Z2145⟩,⟨Z2797,Z6478,Z2797,Z2797⟩⟩,⟨⟨Z693,(R (R Z3994 u8 8) u72 72),(R Z7439 u80 80),Z693⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R (R Z4875 u8 8) u72 72) u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2249,Z5838,Z2249,Z2249⟩,⟨Z2999,Z6714,Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 Z3009 60),Z6719,(R u1 Z5 1)⟩,⟨Z715,(R (R (R Z4011 u8 8) u72 72) u100 100),(R Z7445 u80 80),Z715⟩,⟨(R u29 Z1472 29),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2256 60),(R Z5865 u127 127),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z161,Z3335,Z6856,Z161⟩,⟨Z988,(R Z4390 u103 103),Z7592,Z988⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5128 u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u45 Z2396 45),Z6114,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z429,Z3533,(R Z7071 u80 80),Z429⟩,⟨Z1184,(R (R Z4740 u8 8) u72 72),Z7846,Z1184⟩,⟨Z1950,(R (R Z5402 u84 84) u127 127),Z1950,Z1950⟩,⟨(R u49 Z2590 49),(R Z6309 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z559,Z3718,Z7275,Z559⟩,⟨Z1349,(R (R Z4809 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2156,Z5645,Z2156,Z2156⟩,⟨Z2805,Z6488,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 (R u60 Z3064 60) 64),Z6753,(R u65 Z28 65)⟩,⟨(R Z774 u80 80),Z4087,(R Z7481 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1496 93),(R Z4911 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2298 45),Z5980,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3382,Z6897,(R u1 Z201 1)⟩,⟨(R u93 Z1083 93),Z4548,Z7653,(R u93 Z1083 93)⟩,⟨Z1735,(R Z5227 u103 103),Z1735,Z1735⟩,⟨(R (R Z2484 u80 80) u128 128),Z6150,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z485,Z3574,Z7093,Z485⟩,⟨Z1208,(R (R Z4757 u8 8) u72 72),Z1208,Z1208⟩,⟨Z1975,(R Z5464 u100 100),Z1975,Z1975⟩,⟨(R (R u116 (R (R Z2679 u84 84) u100 100) 116) u124 124),Z6351,(R (R u116 (R (R Z2679 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2679 u84 84) u100 100) 116) u124 124)⟩⟩,⟨⟨Z575,Z3765,Z7309,Z575⟩,⟨Z1383,(R (R Z4827 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2180,(R Z5713 u100 100),Z2180,Z2180⟩,⟨Z2843,Z6550,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3207 u128 128),(R Z6785 u80 80),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4170,Z7509,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R Z4981 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z6016,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3433,(R Z6939 u80 80),(R Z270 u8 8)⟩,⟨Z1131,Z4607,Z7709,Z1131⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5313 u84 84),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2508 113),Z6204,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z510,Z3633,(R Z7173 u80 80),Z510⟩,⟨(R Z1251 u72 72),(R (R (R Z4774 u8 8) u72 72) u100 100),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2036,(R Z5524 u103 103),Z2036,Z2036⟩,⟨Z2754,Z6410,Z2754,Z2754⟩⟩,⟨⟨Z594,Z3856,Z7381,Z594⟩,⟨Z1411,(R (R Z4844 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2212,(R Z5757 u100 100),Z2212,Z2212⟩,⟨(R u116 Z2879 116),Z6588,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 Z3280 64),Z6822,(R u1 Z102 1)⟩,⟨(R Z931 u84 84),(R Z4260 u84 84),Z7536,(R Z931 u84 84)⟩,⟨(R u93 Z1581 93),Z5036,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2357 109),Z6072,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z316,Z3472,Z6990,Z316⟩,⟨Z1158,Z4659,Z7769,Z1158⟩,⟨Z1871,(R (R Z5353 u84 84) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2532 49),Z6258,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z537,Z3674,Z7207,Z537⟩,⟨Z1322,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1322,Z1322⟩,⟨(R u45 Z2089 45),(R Z5576 u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2780,Z6452,Z2780,Z2780⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3884,(R Z7421 u80 80),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1430,(R (R (R Z4862 u8 8) u72 72) u100 100),Z1430,Z1430⟩,⟨Z2238,(R Z5784 u100 100),Z2238,Z2238⟩,⟨(R u60 Z2958 60),Z6676,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3041,Z6729,(R u1 Z9 1)⟩,⟨(R Z721 u80 80),(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z7453 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2262 60),Z5939,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z165,Z3351,Z6861,Z165⟩,⟨Z994,Z4416,Z7615,Z994⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5156 u100 100) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2412 109),Z6124,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3543,(R Z7075 u80 80),(R u65 Z447 65)⟩,⟨Z1193,(R (R Z4744 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1957,Z5418,Z1957,Z1957⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6316 u80 80),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z563,Z3724,Z7290,Z563⟩,⟨Z1357,(R (R Z4814 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2160,(R Z5653 u100 100),Z2160,Z2160⟩,⟨Z2811,Z6500,Z2811,Z2811⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u60 (R Z3076 u52 52) 60),(R Z6764 u80 80),(R u1 Z37 1)⟩,⟨Z781,Z4115,Z7493,Z781⟩,⟨(R u29 Z1501 29),(R Z4927 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2306 45),Z5988,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3388,Z6904,(R u65 Z227 65)⟩,⟨Z1102,(R (R Z4558 u100 100) u103 103),Z7665,Z1102⟩,⟨(R Z1759 u100 100),Z5254,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2490 49),Z6162,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z496,Z3579,Z7114,Z496⟩,⟨Z1216,(R (R Z4761 u8 8) u72 72),Z1216,Z1216⟩,⟨Z1987,(R Z5471 u100 100),Z1987,Z1987⟩,⟨(R u113 Z2708 113),Z6362,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z579,Z3811,Z7313,Z579⟩,⟨Z1389,(R (R Z4831 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2184,(R Z5725 u103 103),Z2184,Z2184⟩,⟨Z2850,Z6558,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3237,(R Z6791 u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4196,Z7514,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z5010,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),Z6030,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z290,Z3452,(R Z6944 u80 80),Z290⟩,⟨Z1135,(R Z4618 u127 127),Z7730,Z1135⟩,⟨Z1819,(R (R Z5319 u84 84) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2512 113),Z6220,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z515,Z3641,Z7181,Z515⟩,⟨(R u29 Z1255 29),(R (R Z4778 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2053 u8 8),Z5538,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2758,Z6418,Z2758,Z2758⟩⟩,⟨⟨Z601,Z3864,(R Z7398 u80 80),Z601⟩,⟨Z1416,(R (R (R Z4849 u8 8) u72 72) u100 100),Z1416,Z1416⟩,⟨Z2217,(R (R Z5763 u100 100) u103 103),Z2217,Z2217⟩,⟨Z2893,Z6596,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3288 64),Z6829,(R u65 Z116 65)⟩,⟨Z936,(R Z4331 u100 100),Z7542,Z936⟩,⟨(R u93 Z1593 93),(R Z5057 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2361 109),Z6082,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z322 u8 8),Z3491,Z7004,(R Z322 u8 8)⟩,⟨Z1167,Z4687,Z7777,Z1167⟩,⟨Z1924,(R (R Z5372 u84 84) u127 127),Z1924,Z1924⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6266,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z544,Z3682,Z7227,Z544⟩,⟨Z1329,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1329,Z1329⟩,⟨(R u109 Z2116 109),Z5601,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2784,Z6460,Z2784,Z2784⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3946,(R Z7426 u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1434,(R (R (R (R Z4867 u8 8) u72 72) u100 100) u127 127),Z1434,Z1434⟩,⟨Z2242,(R Z5794 u103 103),Z2242,Z2242⟩,⟨Z2979,Z6683,Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3048 u124 124) u127 127),Z6736,(R u65 Z20 65)⟩,⟨Z747,(R (R Z4029 u8 8) u72 72),(R Z7458 u80 80),Z747⟩,⟨(R u93 Z1488 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2275,Z5960,Z2275,Z2275⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3357,Z6874,(R (R Z189 u72 72) u100 100)⟩,⟨Z1001,(R Z4475 u100 100),Z7634,Z1001⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5196 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2453,Z6131,Z2453,Z2453⟩⟩,⟨⟨Z471,Z3550,Z7083,Z471⟩,⟨Z1198,(R (R Z4749 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1963,Z5434,Z1963,Z1963⟩,⟨(R u113 Z2614 113),(R Z6332 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z567,Z3737,(R Z7297 u80 80),Z567⟩,⟨Z1362,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1362,Z1362⟩,⟨Z2170,(R Z5666 u100 100),Z2170,Z2170⟩,⟨(R (R Z2834 u103 103) u127 127),Z6520,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 (R u93 Z3141 93) 109),Z6774,(R u1 Z41 1)⟩,⟨Z789,Z4139,Z7499,Z789⟩,⟨(R u29 Z1507 29),(R Z4940 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z5996,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z244,Z3415,Z6915,Z244⟩,⟨Z1114,(R Z4583 u100 100),Z7680,Z1114⟩,⟨Z1763,(R Z5267 u127 127),Z1763,Z1763⟩,⟨(R u49 Z2494 49),Z6178,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z502,Z3593,Z7130,Z502⟩,⟨(R Z1226 u8 8),(R (R Z4766 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1999,Z5475,Z1999,Z1999⟩,⟨(R u113 Z2720 113),Z6372,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z583,Z3821,Z7336,Z583⟩,⟨Z1395,(R (R Z4836 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2188,Z5745,Z2188,Z2188⟩,⟨(R u64 Z2860 64),Z6569,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨Z88,(R u64 (R u60 Z3269 60) 64),Z6803,Z88⟩,⟨Z904,Z4219,Z7522,Z904⟩,⟨(R u29 Z1556 29),(R Z5019 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2333 45),Z6050,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3458,Z6950,(R Z295 u72 72)⟩,⟨Z1143,(R Z4625 u103 103),Z7743,Z1143⟩,⟨Z1825,(R (R Z5339 u84 84) u127 127),Z1825,Z1825⟩,⟨(R u113 Z2517 113),Z6242,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z522,Z3647,(R Z7193 u80 80),Z522⟩,⟨(R u93 Z1286 93),(R (R (R Z4783 u8 8) u72 72) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5546 u100 100),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2768,Z6430,Z2768,Z2768⟩⟩,⟨⟨Z611,Z3876,(R Z7402 u80 80),Z611⟩,⟨(R u60 Z1420 60),(R (R Z4853 u8 8) u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2222,(R Z5772 u100 100),Z2222,Z2222⟩,⟨(R u113 Z2921 113),Z6612,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3320,Z6834,(R u65 Z126 65)⟩,⟨Z960,(R Z4340 u103 103),Z7548,Z960⟩,⟨(R u64 Z1625 64),(R (R Z5080 u84 84) u103 103),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2365 109),Z6091,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z343,Z3498,Z7029,Z343⟩,⟨Z1175,(R Z4732 u127 127),Z7798,Z1175⟩,⟨Z1937,(R (R Z5376 u84 84) u100 100),Z1937,Z1937⟩,⟨(R u113 Z2556 113),Z6286,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z548,Z3690,Z7241,Z548⟩,⟨Z1336,(R (R Z4801 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2136,(R (R Z5609 u100 100) u103 103),Z2136,Z2136⟩,⟨Z2792,Z6468,Z2792,Z2792⟩⟩,⟨⟨Z684,(R (R Z3990 u8 8) u72 72),(R Z7432 u80 80),Z684⟩,⟨Z1451,(R (R Z4871 u8 8) u72 72),Z1451,Z1451⟩,⟨Z2246,(R Z5828 u103 103),Z2246,Z2246⟩,⟨(R Z2995 u124 124),Z6696,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u60 Z3053 60) 64),Z6745,(R u65 Z24 65)⟩,⟨Z768,(R (R Z4043 u8 8) u72 72),(R Z7466 u80 80),Z768⟩,⟨(R u93 Z1492 93),(R (R (R Z4897 u8 8) u72 72) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5970 u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3373,Z6887,(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨(R u29 Z1050 29),Z4520,Z7643,(R u29 Z1050 29)⟩,⟨Z1723,(R Z5206 u84 84),Z1723,Z1723⟩,⟨Z2466,Z6138,Z2466,Z2466⟩⟩,⟨⟨Z478,Z3566,Z7087,Z478⟩,⟨Z1202,(R (R Z4753 u8 8) u72 72),Z1202,Z1202⟩,⟨Z1971,(R Z5454 u100 100),Z1971,Z1971⟩,⟨(R (R u116 (R Z2675 u100 100) 116) u124 124),(R Z6342 u80 80),(R (R u116 (R Z2675 u100 100) 116) u124 124),(R (R u116 (R Z2675 u100 100) 116) u124 124)⟩⟩,⟨⟨Z571,Z3756,(R Z7302 u80 80),Z571⟩,⟨Z1370,(R (R Z4822 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2176,(R Z5681 u103 103),Z2176,Z2176⟩,⟨(R (R Z2838 u103 103) u127 127),Z6538,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3169 64),(R Z6781 u80 80),(R u1 Z45 1)⟩,⟨(R Z798 u8 8),Z4156,Z7504,(R Z798 u8 8)⟩,⟨(R u93 Z1527 93),Z4957,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),Z6004,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z257,Z3424,(R Z6934 u80 80),Z257⟩,⟨Z1121,(R Z4591 u103 103),Z7692,Z1121⟩,⟨Z1788,(R Z5287 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2499 49),Z6194,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z506,Z3613,Z7154,Z506⟩,⟨Z1236,(R (R Z4770 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2031,(R Z5493 u127 127),Z2031,Z2031⟩,⟨Z2744,Z6402,Z2744,Z2744⟩⟩,⟨⟨Z589,Z3830,Z7357,Z589⟩,⟨Z1407,(R (R Z4840 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2199,(R Z5752 u127 127),Z2199,Z2199⟩,⟨(R u116 Z2872 116),Z6576,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 (R u60 Z3275 60) 64),Z6816,(R u1 Z92 1)⟩,⟨Z926,Z4239,Z7531,Z926⟩,⟨(R u29 Z1567 29),(R Z5030 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2337 45),Z6064,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3464,Z6959,(R Z299 u72 72)⟩,⟨Z1147,(R Z4644 u103 103),Z7751,Z1147⟩,⟨Z1833,(R Z5343 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2528 49),Z6250,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z531,Z3656,(R Z7200 u80 80),Z531⟩,⟨Z1307,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1307,Z1307⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5559 u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2774,Z6440,Z2774,Z2774⟩⟩,⟨⟨(R Z617 u80 80),Z3880,(R Z7408 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1426 60),(R (R (R Z4858 u8 8) u72 72) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2232,(R (R Z5778 u100 100) u127 127),Z2232,Z2232⟩,⟨Z2946,Z6620,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3326,Z6846,(R u65 Z130 65)⟩,⟨(R Z983 u84 84),(R Z4368 u127 127),Z7571,(R Z983 u84 84)⟩,⟨Z1643,Z5093,Z1643,Z1643⟩,⟨(R u45 Z2386 45),Z6106,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3505,Z7065,(R (R Z350 u72 72) u103 103)⟩,⟨Z1180,(R (R Z4736 u8 8) u72 72),Z7815,Z1180⟩,⟨Z1946,(R (R (R Z5381 u84 84) u100 100) u127 127),Z1946,Z1946⟩,⟨(R u49 Z2586 49),(R Z6300 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z555,Z3710,Z7255,Z555⟩,⟨Z1345,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1345,Z1345⟩,⟨Z2150,(R Z5615 u100 100),Z2150,Z2150⟩,⟨Z2801,Z6480,Z2801,Z2801⟩⟩,⟨⟨Z694,(R (R Z3995 u8 8) u72 72),(R Z7440 u80 80),Z694⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R (R Z4876 u8 8) u72 72) u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2250 60),Z5845,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3002 60),Z6715,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3015,Z6726,(R u1 Z6 1)⟩,⟨(R Z718 u80 80),(R (R Z4015 u8 8) u72 72),(R Z7446 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),(R (R (R (R Z4882 u8 8) u72 72) u103 103) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2257,(R Z5868 u127 127),Z2257,Z2257⟩⟩,⟨⟨(R Z162 u8 8),Z3337,Z6858,(R Z162 u8 8)⟩,⟨Z990,(R Z4392 u103 103),Z7598,Z990⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5148 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2397 45),Z6118,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3536,(R Z7072 u80 80),(R u65 Z434 65)⟩,⟨Z1186,(R (R (R Z4741 u8 8) u72 72) u100 100),Z1186,Z1186⟩,⟨Z1951,(R (R Z5411 u84 84) u127 127),Z1951,Z1951⟩,⟨(R u49 Z2591 49),(R Z6310 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z560,Z3719,Z7276,Z560⟩,⟨Z1353,(R (R Z4811 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2157,Z5648,Z2157,Z2157⟩,⟨Z2807,Z6494,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u60 Z3065 60) 64),Z6757,(R u65 Z34 65)⟩,⟨Z776,Z4088,(R Z7484 u80 80),Z776⟩,⟨(R u93 Z1497 93),(R Z4913 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),Z5982,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z218,Z3384,Z6899,Z218⟩,⟨Z1091,(R Z4552 u127 127),Z7655,Z1091⟩,⟨Z1736,(R Z5239 u103 103),Z1736,Z1736⟩,⟨(R (R Z2485 u80 80) u128 128),Z6152,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z486,Z3575,Z7095,Z486⟩,⟨Z1210,(R (R (R Z4758 u8 8) u72 72) u100 100),Z1210,Z1210⟩,⟨Z1976,(R (R Z5465 u100 100) u103 103),Z1976,Z1976⟩,⟨(R (R u116 (R (R Z2680 u84 84) u100 100) 116) u124 124),Z6354,(R (R u116 (R (R Z2680 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2680 u84 84) u100 100) 116) u124 124)⟩⟩,⟨⟨Z576,Z3767,Z7310,Z576⟩,⟨Z1384,(R (R (R Z4828 u8 8) u72 72) u100 100),Z1384,Z1384⟩,⟨Z2181,(R Z5715 u100 100),Z2181,Z2181⟩,⟨Z2844,Z6552,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3208 u128 128),(R Z6786 u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4175,Z7510,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),(R Z4983 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),Z6020,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z273 u8 8),Z3434,(R Z6941 u80 80),(R Z273 u8 8)⟩,⟨Z1132,Z4608,Z7710,Z1132⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5316 u84 84),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2509 113),Z6214,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z511,Z3635,Z7174,Z511⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4775 u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2038,Z5526,Z2038,Z2038⟩,⟨Z2755,Z6412,Z2755,Z2755⟩⟩,⟨⟨Z595,Z3858,Z7390,Z595⟩,⟨Z1412,(R (R Z4845 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2213,(R Z5759 u100 100),Z2213,Z2213⟩,⟨Z2882,Z6590,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 (R u60 Z3281 60) 64),Z6824,(R u1 Z103 1)⟩,⟨(R Z932 u84 84),(R Z4280 u84 84),Z7537,(R Z932 u84 84)⟩,⟨(R u93 Z1582 93),(R Z5041 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2358 109),Z6073,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z317,Z3475,Z6994,Z317⟩,⟨Z1164,Z4667,Z7771,Z1164⟩,⟨(R u45 Z1873 45),(R (R Z5355 u84 84) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6260,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z539,Z3675,Z7208,Z539⟩,⟨Z1323,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1323,Z1323⟩,⟨(R u45 Z2090 45),Z5577,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2781,Z6454,Z2781,Z2781⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3885,(R Z7423 u80 80),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u60 Z1431 60),(R (R (R Z4863 u8 8) u72 72) u100 100),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2239,(R (R Z5785 u100 100) u127 127),Z2239,Z2239⟩,⟨(R u60 Z2959 60),Z6678,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3045,(R Z6733 u80 80),(R u1 Z12 1)⟩,⟨Z722,(R (R Z4023 u8 8) u72 72),(R Z7454 u80 80),Z722⟩,⟨(R u93 Z1485 93),(R (R (R Z4888 u8 8) u72 72) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2264,Z5954,Z2264,Z2264⟩⟩,⟨⟨(R Z166 u8 8),Z3352,Z6864,(R Z166 u8 8)⟩,⟨Z995,(R Z4431 u100 100),Z7616,Z995⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5158,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),Z6126,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z459,Z3545,(R Z7077 u80 80),Z459⟩,⟨Z1195,(R (R Z4745 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1960,Z5422,Z1960,Z1960⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6318 u80 80),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z564,Z3725,(R Z7293 u80 80),Z564⟩,⟨Z1358,(R (R Z4815 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2162,(R Z5655 u103 103),Z2162,Z2162⟩,⟨Z2812,Z6504,Z2812,Z2812⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 (R u29 Z3115 29) 45),Z6768,(R u1 Z38 1)⟩,⟨Z783,Z4123,Z7494,Z783⟩,⟨(R u29 Z1502 29),(R Z4929 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2312 45),Z5990,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3410,Z6910,(R u65 Z232 65)⟩,⟨Z1107,(R (R Z4560 u100 100) u103 103),Z7668,Z1107⟩,⟨(R Z1760 u100 100),Z5256,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2491 49),Z6164,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z497,Z3585,Z7124,Z497⟩,⟨Z1223,(R (R Z4762 u8 8) u72 72),Z1223,Z1223⟩,⟨Z1993,(R (R Z5472 u100 100) u127 127),Z1993,Z1993⟩,⟨(R u113 Z2713 113),Z6366,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z580,Z3813,Z7317,Z580⟩,⟨Z1391,(R (R Z4832 u8 8) u72 72),Z1391,Z1391⟩,⟨Z2185,Z5736,Z2185,Z2185⟩,⟨(R u64 Z2854 64),Z6560,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 (R u60 Z3265 60) 64),Z6794,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4203,Z7515,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),(R Z5011 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2329,Z6034,Z2329,Z2329⟩⟩,⟨⟨Z291,Z3454,Z6946,Z291⟩,⟨Z1137,(R Z4619 u127 127),Z7736,Z1137⟩,⟨Z1820,(R Z5328 u84 84),Z1820,Z1820⟩,⟨(R u113 Z2513 113),(R Z6234 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z518,Z3642,Z7183,Z518⟩,⟨(R u29 Z1267 29),(R (R Z4779 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2055 u8 8),(R Z5541 u127 127),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2760,Z6420,Z2760,Z2760⟩⟩,⟨⟨Z605,Z3866,(R Z7399 u80 80),Z605⟩,⟨(R u60 Z1417 60),(R (R Z4850 u8 8) u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2218,(R (R Z5766 u100 100) u103 103),Z2218,Z2218⟩,⟨(R u49 Z2895 49),Z6602,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3317,Z6830,(R u65 Z117 65)⟩,⟨Z941,Z4334,Z7543,Z941⟩,⟨Z1606,Z5066,Z1606,Z1606⟩,⟨(R u109 Z2362 109),Z6086,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z323 u8 8),Z3493,Z7017,(R Z323 u8 8)⟩,⟨Z1169,Z4715,Z7780,Z1169⟩,⟨Z1925,(R (R Z5373 u84 84) u100 100),Z1925,Z1925⟩,⟨(R u113 Z2553 113),Z6274,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z545,Z3684,Z7233,Z545⟩,⟨Z1330,(R (R (R (R Z4798 u8 8) u72 72) u84 84) u127 127),Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z5606,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,Z6462,Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z3975 u8 8) u72 72),(R Z7427 u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1440,Z1440⟩,⟨Z2243,(R (R Z5795 u103 103) u127 127),Z2243,Z2243⟩,⟨Z2991,Z6684,Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3049 u124 124),Z6739,(R u65 Z21 65)⟩,⟨Z748,(R (R Z4031 u8 8) u72 72),(R Z7459 u80 80),Z748⟩,⟨(R u93 Z1489 93),(R (R (R Z4893 u8 8) u72 72) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2281,Z5962,Z2281,Z2281⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3359,Z6875,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1003,Z4491,Z7635,Z1003⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5198 u84 84) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u64 Z2454 64),Z6132,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z472,Z3553,Z7084,Z472⟩,⟨Z1199,(R (R (R Z4750 u8 8) u72 72) u127 127),Z1199,Z1199⟩,⟨Z1965,Z5436,Z1965,Z1965⟩,⟨(R u113 Z2615 113),(R Z6334 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z568,Z3738,(R Z7298 u80 80),Z568⟩,⟨Z1365,(R (R Z4819 u8 8) u72 72),Z1365,Z1365⟩,⟨Z2171,(R Z5667 u100 100),Z2171,Z2171⟩,⟨(R Z2835 u127 127),Z6533,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 (R u93 Z3150 93) 109),Z6777,(R u1 Z42 1)⟩,⟨Z790,Z4143,Z7501,Z790⟩,⟨(R u29 Z1508 29),(R Z4941 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2316 109),Z5998,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z247,Z3417,Z6918,Z247⟩,⟨Z1116,(R (R Z4587 u100 100) u127 127),Z7685,Z1116⟩,⟨Z1765,(R Z5275 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2495 49),Z6182,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z503,Z3594,Z7132,Z503⟩,⟨(R Z1227 u8 8),(R (R (R Z4767 u8 8) u72 72) u127 127),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2001,Z5479,Z2001,Z2001⟩,⟨(R u113 Z2726 113),Z6382,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z584,Z3823,Z7346,Z584⟩,⟨Z1396,(R (R (R Z4837 u8 8) u72 72) u127 127),Z1396,Z1396⟩,⟨Z2189,(R Z5746 u127 127),Z2189,Z2189⟩,⟨(R u116 Z2867 116),Z6570,(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 (R u60 Z3270 60) 64),Z6804,(R u1 Z89 1)⟩,⟨Z906,Z4220,Z7523,Z906⟩,⟨(R u29 Z1564 29),(R (R Z5020 u100 100) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),Z6054,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3460,Z6951,(R Z296 u72 72)⟩,⟨Z1144,(R Z4627 u103 103),Z7745,Z1144⟩,⟨Z1827,(R Z5340 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2521 113),Z6244,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z524,Z3649,(R Z7195 u80 80),Z524⟩,⟨(R u93 Z1287 93),(R (R (R Z4784 u8 8) u72 72) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5547 u100 100),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2771,Z6432,Z2771,Z2771⟩⟩,⟨⟨(R Z613 u80 80),Z3877,(R Z7403 u80 80),(R Z613 u80 80)⟩,⟨Z1421,(R (R Z4854 u8 8) u72 72),Z1421,Z1421⟩,⟨Z2223,(R (R Z5773 u100 100) u127 127),Z2223,Z2223⟩,⟨(R u113 Z2927 113),Z6614,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3321,Z6837,(R u65 Z127 65)⟩,⟨Z962,Z4347,Z7549,Z962⟩,⟨(R u64 Z1626 64),(R Z5083 u84 84),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2382,Z6094,Z2382,Z2382⟩⟩,⟨⟨(R Z347 u72 72),Z3500,Z7039,(R Z347 u72 72)⟩,⟨Z1177,(R (R Z4733 u8 8) u72 72),Z7800,Z1177⟩,⟨Z1940,(R (R Z5377 u84 84) u100 100),Z1940,Z1940⟩,⟨(R u113 Z2557 113),Z6287,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z550,Z3691,Z7243,Z550⟩,⟨Z1341,(R (R Z4802 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2138,(R Z5610 u100 100),Z2138,Z2138⟩,⟨Z2795,Z6474,Z2795,Z2795⟩⟩,⟨⟨Z686,(R (R Z3991 u8 8) u72 72),(R Z7435 u80 80),Z686⟩,⟨(R Z1460 u84 84),(R (R Z4872 u8 8) u72 72),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2247,(R (R Z5831 u103 103) u127 127),Z2247,Z2247⟩,⟨(R Z2996 u124 124),Z6701,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 Z3055 60),Z6748,(R u65 Z25 65)⟩,⟨(R Z771 u80 80),(R (R (R Z4047 u8 8) u72 72) u127 127),(R Z7469 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z4899 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5972 u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩⟩,⟨⟨Z194,Z3375,Z6889,Z194⟩,⟨(R u93 Z1070 93),Z4531,Z7645,(R u93 Z1070 93)⟩,⟨Z1729,(R (R Z5207 u84 84) u127 127),Z1729,Z1729⟩,⟨Z2472,Z6140,Z2472,Z2472⟩⟩,⟨⟨Z480,Z3568,Z7088,Z480⟩,⟨Z1203,(R (R Z4754 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1972,Z5455,Z1972,Z1972⟩,⟨(R (R u116 (R Z2676 u84 84) 116) u124 124),(R Z6343 u80 80),(R (R u116 (R Z2676 u84 84) 116) u124 124),(R (R u116 (R Z2676 u84 84) 116) u124 124)⟩⟩,⟨⟨Z572,Z3758,(R Z7305 u80 80),Z572⟩,⟨Z1380,(R (R Z4824 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2177,Z5693,Z2177,Z2177⟩,⟨(R (R Z2839 u103 103) u127 127),Z6540,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3183,(R Z6782 u80 80),(R u65 Z62 65)⟩,⟨(R Z799 u8 8),(R Z4159 u103 103),Z7505,(R Z799 u8 8)⟩,⟨(R u93 Z1528 93),Z4960,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2320 109),Z6010,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z267,Z3427,(R Z6935 u80 80),Z267⟩,⟨Z1122,(R Z4592 u103 103),Z7697,Z1122⟩,⟨Z1789,(R Z5290 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2505 49),Z6198,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z507,Z3615,Z7165,Z507⟩,⟨Z1242,(R (R Z4771 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2032,Z5504,Z2032,Z2032⟩,⟨Z2748,Z6404,Z2748,Z2748⟩⟩,⟨⟨Z590,Z3840,Z7368,Z590⟩,⟨Z1408,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1408,Z1408⟩,⟨Z2209,(R (R Z5753 u100 100) u103 103),Z2209,Z2209⟩,⟨(R u116 Z2873 116),Z6582,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 (R u60 Z3276 60) 64),Z6818,(R u1 Z99 1)⟩,⟨Z927,Z4247,Z7532,Z927⟩,⟨(R u29 Z1568 29),(R Z5032 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2338 45),Z6066,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z300,Z3465,Z6960,Z300⟩,⟨Z1148,(R (R Z4647 u103 103) u127 127),Z7752,Z1148⟩,⟨Z1836,(R Z5345 u84 84),Z1836,Z1836⟩,⟨(R u49 Z2529 49),Z6252,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z533,Z3665,Z7203,Z533⟩,⟨Z1309,(R (R (R (R Z4789 u8 8) u72 72) u84 84) u100 100),Z1309,Z1309⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z5560 u103 103),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2775,Z6442,Z2775,Z2775⟩⟩,⟨⟨Z618,Z3881,(R Z7409 u80 80),Z618⟩,⟨Z1427,(R (R (R Z4859 u8 8) u72 72) u100 100),Z1427,Z1427⟩,⟨Z2235,(R Z5779 u100 100),Z2235,Z2235⟩,⟨(R u60 Z2947 60),Z6624,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨Z139,Z3327,Z6851,Z139⟩,⟨(R Z984 u84 84),Z4386,Z7575,(R Z984 u84 84)⟩,⟨(R Z1653 u80 80),Z5096,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2393 45),Z6108,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3506,Z7066,(R (R Z351 u72 72) u103 103)⟩,⟨Z1181,(R (R Z4737 u8 8) u72 72),Z7825,Z1181⟩,⟨Z1947,(R (R Z5382 u84 84) u103 103),Z1947,Z1947⟩,⟨(R u49 Z2587 49),(R Z6302 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z556,Z3712,Z7260,Z556⟩,⟨Z1346,(R (R Z4806 u8 8) u72 72),Z1346,Z1346⟩,⟨Z2151,(R (R Z5616 u100 100) u127 127),Z2151,Z2151⟩,⟨Z2802,Z6482,Z2802,Z2802⟩⟩,⟨⟨Z695,(R (R Z3996 u8 8) u72 72),(R Z7441 u80 80),Z695⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R (R Z4877 u8 8) u72 72) u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2251,(R Z5852 u127 127),Z2251,Z2251⟩,⟨(R u60 Z3003 60),(R Z6716 u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36644 ok36644)
