import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s39509 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 127557845188696) (lf 57349)) (node (lf 119307280507017) (lf 864790088797028387) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974297) (lf 774704903452196892) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321375) (lf 105565196386356) (lf 15101321375) (lf 15101321375))) (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 139648916504700) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 6641584558137745408030) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118569510) (lf 117660629778496) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11610988677) (lf 3219847) (lf 11610988677) (lf 11610988677)) (node (lf 59926403964965) (lf 900799095949033488) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 10604216350) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194343) (lf 1114120) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339626131) (lf 89620667334684) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864341) (lf 7896017195049270280216) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 864785694777147436) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 118757188632596) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1204363) (lf 3326245) (lf 8560262117887677497380) (lf 1204363)) (node (lf 10478164998020038557708) (lf 900825483422752832) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 516147) (lf 7379508363183486566428) (lf 516147) (lf 516147)) (node (lf 942147) (lf 963869284625989684) (lf 942147) (lf 942147))) (node (node (lf 84122371432581) (lf 3359067) (lf 84122371432581) (lf 84122371432581)) (node (lf 6715398561535624495238) (lf 6420169578360718196752) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1614019) (lf 6715398556030482104350) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 117661166649416) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956871) (lf 878287698908119056) (lf 9731956871) (lf 9731956871)) (node (lf 1062944631225090188) (lf 1143993478646038544) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129757137633420) (lf 864783493069537320) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584194665) (lf 8560036922513145774088) (lf 7584194665) (lf 7584194665))) (node (node (lf 47832447000599) (lf 819744752982736926) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 105563317338136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106603593) (lf 1008900882853265452) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114734785) (lf 127553416003606) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 130854232637496) (lf 4630814725)) (node (lf 122058542669966) (lf 109964250021960) (lf 122058542669966) (lf 122058542669966)) (node (lf 4094074925) (lf 7896071240443822080028) (lf 4094074925) (lf 4094074925)) (node (lf 1597603) (lf 1008906378532257846) (lf 1597603) (lf 1597603))) (node (node (lf 1006739467) (lf 3309923) (lf 1006739467) (lf 1006739467)) (node (lf 10920724715757726105608) (lf 86871082516496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15503794375) (lf 9371756724247253647390) (lf 15503794375) (lf 15503794375)) (node (lf 16040960235) (lf 1144037459110920276) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140957193) (lf 1143993478645309456) (lf 1140957193) (lf 1140957193)) (node (lf 105015105872015) (lf 711652309645639704) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513271053890682896) (lf 8855446054063609479208) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 2007157) (lf 8707754990291166740488) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 89620801880094) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 9371909843336049639448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687640) (lf 8264961095818015064110) (lf 123159866687640) (lf 123159866687640)) (node (lf 3318163) (lf 108862657576996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 3522881) (lf 135254426697816) (lf 1543626759)) (node (lf 55528894341157) (lf 15033172003) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 8265105201110486532124) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 139650191573046) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887652997286160605194) (lf 3285391) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1400875) (lf 95667175669776) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 9371846796239801221150) (lf 7047028805) (lf 7047028805)) (node (lf 132507057823917) (lf 1144031961553010774) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161436819) (lf 89620399226904) (lf 14161436819) (lf 14161436819)) (node (lf 12282405043) (lf 94568200896536) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254355) (lf 810742496564248620) (lf 65426915254355) (lf 65426915254355)) (node (lf 69826975260759) (lf 82472901722126) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 48929945346069) (lf 1080958476085461027) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 7379409283991684235292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 9371909855430677545006) (lf 8389369941) (lf 8389369941)) (node (lf 3326221) (lf 2015350) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286739) (lf 3473693) (lf 91270471270436) (lf 286739)) (node (lf 119309428007061) (lf 12080021539) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703145) (lf 774704906136551452) (lf 106115288703145) (lf 106115288703145)) (node (lf 2089183) (lf 8855337974269622157364) (lf 2089183) (lf 2089183))) (node (node (lf 40134926082057) (lf 3375445) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540203047) (lf 6346364587667236257808) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047702584) (lf 92369580261406) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 1008911877969543232) (lf 15638257831) (lf 15638257831))) (node (node (lf 17043571204107) (lf 3441021) (lf 17043571204107) (lf 17043571204107)) (node (lf 11068532865973856059428) (lf 9664364560) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044945627757707400) (lf 8264916056523206393896) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194287) (lf 118756383326216) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516339626117) (lf 1080971123422527516) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 810731504132325400) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164759) (lf 963864884029325356) (lf 135804116164759) (lf 135804116164759)) (node (lf 1711436585126035516) (lf 107762072190996) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1597587) (lf 3309867) (lf 107763280150566) (lf 1597587)) (node (lf 120958896808084) (lf 1008913531800387648) (lf 120958896808084) (lf 120958896808084)) (node (lf 1564861) (lf 8855247889082935050268) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 131953475846196) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3539291) (lf 110511187370117) (lf 110511187370117)) (node (lf 8486322024707295297670) (lf 702640712344371216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042054213) (lf 95668115193886) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789388457) (lf 131954818023496) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 96217938911371) (lf 819744752043212816) (lf 96217938911371) (lf 96217938911371)) (node (lf 1433647) (lf 7084252369413516525592) (lf 1433647) (lf 1433647)) (node (lf 15973728454) (lf 7896107275837910876200) (lf 15973728454) (lf 15973728454)) (node (lf 16175194345) (lf 118756383326216) (lf 16175194345) (lf 16175194345))) (node (node (lf 47830836371463) (lf 89620801552414) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857884217955877012) (lf 8265042148516679974936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106505241) (lf 9372026947921477763116) (lf 48934106505241) (lf 48934106505241)) (node (lf 17047617728) (lf 91269531746326) (lf 17047617728) (lf 17047617728)))) (node (node (node (lf 11074084997) (lf 3211577) (lf 118760409858116) (lf 11074084997)) (node (lf 319523) (lf 688195) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 9371810766343270563868) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 1144014369366638646) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3211625) (lf 11476770955) (lf 11476770955)) (node (lf 128105521160359) (lf 7084306408210998558736) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430036103) (lf 819742001921966110) (lf 14430036103) (lf 14430036103)) (node (lf 1941613) (lf 1015892) (lf 1941613) (lf 1941613))) (node (node (lf 79724123619464) (lf 734173610880778264) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071961176664260774) (lf 711652312329994264) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 131952670539816) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300533) (lf 8707836055084459556872) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 118208171532423) (lf 1144021518340046878) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 9371954879332323426328) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 8265006131814288850990) (lf 778333) (lf 778333)) (node (lf 3416479) (lf 1359910) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 134156257230956) (lf 4765048839)) (node (lf 99517413531813) (lf 123156242071648) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341879) (lf 9371909845535072895004) (lf 8523341879) (lf 8523341879)) (node (lf 16443547813) (lf 8855337980866691924032) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731940491) (lf 3482023) (lf 9731940491) (lf 9731940491)) (node (lf 3154468875) (lf 810727103401459728) (lf 3154468875) (lf 3154468875)) (node (lf 57729259970569) (lf 10603888670) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 1144037459111149664) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 1143997876692082712) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308953267) (lf 7084333434206809341976) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 98967589650476) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975031351) (lf 134149948997646) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48929945329673) (lf 13087637548) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813353) (lf 86871887822876) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101304989) (lf 131953073193006) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 129754720993336) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 9002758795676143108132) (lf 1138821)) (node (lf 972878684850667668) (lf 1144013272338382900) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495992488) (lf 7895990175650529263644) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510338137) (lf 963869282075836468) (lf 6510338137) (lf 6510338137))) (node (node (lf 79791760605869320014209030) (lf 3539285) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 100617059377319) (lf 7084234350616960499728) (lf 100617059377319) (lf 100617059377319)) (node (lf 175926223011896) (lf 7084324430306089467934) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577781959) (lf 9372026958916594040896) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603750407) (lf 3359103) (lf 25840603750407) (lf 25840603750407)) (node (lf 95119232770189) (lf 963849493416689680) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906611397) (lf 8264925063722461151272) (lf 15906611397) (lf 15906611397)) (node (lf 140203773452463) (lf 6125057697579801018376) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 810731505810817156) (lf 13087506460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 8264961083723387158552) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 94566322176044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1720444884563509310) (lf 129752305074196) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1409359877) (lf 3440941) (lf 135251071254566) (lf 1409359877)) (node (lf 1288063580368977934) (lf 105561438289955) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564843) (lf 7379517370382741323804) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 139650057355316) (lf 1990887) (lf 1990887))) (node (node (lf 110512261177481) (lf 3440993) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112241189) (lf 702640715028725776) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369576645) (lf 7084360459103108497438) (lf 15369576645) (lf 15369576645)) (node (lf 1080992019110461608) (lf 1008923970718318676) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10671480967) (lf 79170474893328) (lf 10671480967) (lf 10671480967)) (node (lf 11142112669538808283150) (lf 8264843990133075312664) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130856783495310) (lf 963862685006069800) (lf 130856783495310) (lf 130856783495310)) (node (lf 7852679219) (lf 8560117987306438590472) (lf 7852679219) (lf 7852679219))) (node (node (lf 100615582834835) (lf 963859941058854942) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508519) (lf 1080947480969510936) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287234073) (lf 7084360467899201519662) (lf 53332287234073) (lf 53332287234073)) (node (lf 16107962560) (lf 129752439291926) (lf 16107962560) (lf 16107962560)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 134153572876356) (lf 13221601413)) (node (lf 1368227) (lf 139648916504660) (lf 1368227) (lf 1368227)) (node (lf 12953559197) (lf 900805695703154716) (lf 12953559197) (lf 12953559197)) (node (lf 7315693605) (lf 9371909859828724056118) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559947) (lf 3178861) (lf 15944059559947) (lf 15944059559947)) (node (lf 128104447385737) (lf 6715389541134645952528) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 8855301933377975222302) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930605) (lf 123159664394326) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731932296) (lf 810737553325326360) (lf 9731932296) (lf 9731932296)) (node (lf 8781505959233624260750) (lf 92369177608216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 1144006672785571880) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 90169349013516) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7895918115861830975622) (lf 1008898681950724136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418967) (lf 10201563160) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 963865983540953134) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 1507384) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 9002902928456405270596) (lf 11208302727)) (node (lf 125906229469349) (lf 16107724912) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575607) (lf 9371954881531346681884) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 963875879145603136) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321394720901) (lf 3162487) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611234443) (lf 9371756716550672252944) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 8855401012569777553438) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438324271) (lf 17046683772) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29138736029701) (lf 756694358065217564) (lf 29138736029701) (lf 29138736029701)) (node (lf 31339638579237) (lf 8264925054926368129048) (lf 31339638579237) (lf 31339638579237)) (node (lf 103366625961301253300994070) (lf 819749695819005996) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421687) (lf 135249460641806) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10330573011789929414664) (lf 900815593925050414) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772715033) (lf 7084306414808068325404) (lf 31339772715033) (lf 31339772715033)) (node (lf 8523620447) (lf 8264961099116549947444) (lf 8523620447) (lf 8523620447)) (node (lf 3178773) (lf 118760409858116) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 129753378816036) (lf 1138823)) (node (lf 1279055281468375052) (lf 12215148598) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 864792845361676440) (lf 783712105391308828) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709958095064) (lf 98964368687156) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 110510650499207) (lf 3490135) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005875314855) (lf 684626316519211024) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 8264916051025648255006) (lf 565315) (lf 565315)) (node (lf 13282160193960349040712) (lf 1080973869248577608) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96216999387275) (lf 3473791) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739076749) (lf 1080943083728535568) (lf 130303739076749) (lf 130303739076749)) (node (lf 15839494340) (lf 8264952085320225423400) (lf 15839494340) (lf 15839494340)) (node (lf 1974385) (lf 9002749773083725561864) (lf 1974385) (lf 1974385))) (node (node (lf 17044108140563) (lf 756694358199435294) (lf 17044108140563) (lf 17044108140563)) (node (lf 101716973625493) (lf 864774696976515096) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 117659287601196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783935) (lf 9076843000750429503508) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 2483134469) (lf 3457327) (lf 107764488110136) (lf 2483134469)) (node (lf 10551960982613777367054) (lf 13422362659) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575925) (lf 819740902410338332) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 105565330604086) (lf 1925315) (lf 1925315))) (node (node (lf 7379454313395251101828) (lf 3162467) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 6641539514444890226704) (lf 31338833158153) (lf 31338833158153)) (node (lf 56630687883271) (lf 8264952079822667284510) (lf 56630687883271) (lf 56630687883271)) (node (lf 1080992018976014504) (lf 1144031961552699476) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1187857) (lf 10939924496) (lf 1187857) (lf 1187857)) (node (lf 11142328850567594819598) (lf 6346391613663047041048) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7584096273) (lf 92367298920488) (lf 7584096273) (lf 7584096273)) (node (lf 16577880275) (lf 9002893888271801679880) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171548823) (lf 10603487262) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633258007) (lf 8265105198911463276568) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622509721) (lf 810743598760230958) (lf 123709622509721) (lf 123709622509721)) (node (lf 3219847) (lf 91270471270436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 130855172161606) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 14362001475) (lf 29140078370853) (lf 29140078370853)) (node (lf 864795044384964764) (lf 1080949679992766492) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15906709733) (lf 9371954895824997842998) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957921293) (lf 3162479) (lf 24740957921293) (lf 24740957921293)) (node (lf 1044928033423917192) (lf 9371720687753653223440) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4899528713) (lf 900806792530427934) (lf 4899528713) (lf 4899528713)) (node (lf 16175177963) (lf 1080981566635507798) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013707411) (lf 1080947480969371672) (lf 12013707411) (lf 12013707411)) (node (lf 7717953587) (lf 774702704428941336) (lf 7717953587) (lf 7717953587)) (node (lf 102762089264516544363790356) (lf 95669054717996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443654324) (lf 129751768203276) (lf 16443654324) (lf 16443654324))) (node (node (lf 7896026205551422750854) (lf 864785697394393132) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 6346391615862070296604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1144009971320127534) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 1900648) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 8560262136579375169606) (lf 13355835527)) (node (lf 8412526040113757855906) (lf 1597564) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292335) (lf 139648446742556) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 105561438453824) (lf 7449927719) (lf 7449927719))) (node (node (lf 10537279629) (lf 3309943) (lf 10537279629) (lf 10537279629)) (node (lf 15771984011) (lf 9371765723749927010320) (lf 15771984011) (lf 15771984011)) (node (lf 119310502125705) (lf 123155906297886) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503584177088541540398) (lf 82472499068936) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 46732801187861) (lf 819744752848519196) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412517) (lf 9371729699350954491928) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 7379562415175108132908) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310192311) (lf 1212436) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84122774184073) (lf 11677491246) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953443865) (lf 756690507627036700) (lf 35737953443865) (lf 35737953443865)) (node (lf 8523603999) (lf 864790090139303988) (lf 8523603999) (lf 8523603999)) (node (lf 3326231) (lf 127556637229126) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 129756868477016) (lf 90117)) (node (lf 119309428007063) (lf 900818886352863267) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719529) (lf 7895981168451274506268) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827031) (lf 864790092823658548) (lf 1827031) (lf 1827031))) (node (node (lf 22541666230281) (lf 3211601) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239724216359) (lf 139646433460291) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325151) (lf 7084306415907579953182) (lf 17114325151) (lf 17114325151)) (node (lf 16040927463) (lf 963875881695756352) (lf 16040927463) (lf 16040927463))) (node (node (lf 11611119757) (lf 3375485) (lf 11611119757) (lf 11611119757)) (node (lf 59926403964941) (lf 109960827043856) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906121) (lf 139648580960286) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192058031) (lf 101164197019656) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86321931657349) (lf 963856087936163868) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987297813) (lf 8264952076524132401176) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 900814489111822380) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050110474928310) (lf 129752305074196) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1335435) (lf 3309863) (lf 9002983975657512042532) (lf 1335435)) (node (lf 103914386137229) (lf 105558753960000) (lf 103914386137229) (lf 103914386137229)) (node (lf 516139) (lf 810733700471226396) (lf 516139) (lf 516139)) (node (lf 106994141370981130044981282) (lf 9371909858729212428340) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92918464454789) (lf 3391835) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486322024707362447522) (lf 6641530507245635469328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630403) (lf 783713202218582046) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 123158724870216) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96217938927759) (lf 734173610343907344) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062952877763674252) (lf 5829873772398985314328) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14966907023) (lf 8265006128515753967656) (lf 14966907023) (lf 14966907023)) (node (lf 1657386792662171752) (lf 9002758780282980319240) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 30238650327059) (lf 864780749256523806) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 864774699660869656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603545) (lf 9371954890327439704108) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114603713) (lf 129752439291926) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 78582687194285503361908741) (lf 3424565) (lf 134152767569976) (lf 78582687194285503361908741)) (node (lf 999903581552427150) (lf 131948912214083) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4094074909) (lf 8265006121918684200988) (lf 4094074909) (lf 4094074909)) (node (lf 8929278100447367282850) (lf 1080963973643927606) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885787659) (lf 3342691) (lf 2885787659) (lf 2885787659)) (node (lf 101716168335525) (lf 711647914283483152) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512007) (lf 819741999237611550) (lf 13490512007) (lf 13490512007)) (node (lf 15906726059) (lf 16107044948) (lf 15906726059) (lf 15906726059))) (node (node (lf 1224988445433233416) (lf 1144003925214478352) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131403384938639) (lf 8264852997332330070040) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 123156577386536) (lf 1728595) (lf 1728595)) (node (lf 68727329415253) (lf 9002902895471056437256) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118208171532435) (lf 86869740642334) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957927) (lf 8855446045267516456984) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311374549144) (lf 100067235512366) (lf 119311374549144) (lf 119311374549144)) (node (lf 3326211) (lf 118758262374436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 129757942218856) (lf 2617368583)) (node (lf 88255274378863047984037892) (lf 15033720928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 8855401011470265925660) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 1144014369366966326) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887652997286160605188) (lf 3309935) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3154485291) (lf 783705508321542160) (lf 3154485291) (lf 3154485291)) (node (lf 4899512329) (lf 963857187447930910) (lf 4899512329) (lf 4899512329)) (node (lf 16175177901) (lf 131956428636256) (lf 16175177901) (lf 16175177901))) (node (node (lf 945853788350218387) (lf 83571205759000) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12148170899) (lf 774702707113295896) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 7896017206044386557996) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975260727) (lf 90169483231246) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 31337759301641) (lf 1080958476085649452) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 711654508668895260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 123156980039726) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 108863999754296) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548883) (lf 3490077) (lf 6789149506826970382372) (lf 548883)) (node (lf 119309428007049) (lf 12080930868) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288703129) (lf 9371720694350722990108) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826975) (lf 109963242962996) (lf 1826975) (lf 1826975))) (node (node (lf 79791760533807327459983364) (lf 3391829) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003266567) (lf 6420151563962208682000) (lf 56628003266567) (lf 56628003266567)) (node (lf 1441187619047702584) (lf 756691607138664478) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 9371954901322555981888) (lf 16577847527) (lf 16577847527))) (node (node (lf 17043571204103) (lf 3473789) (lf 17043571204103) (lf 17043571204103)) (node (lf 11068532857727317475340) (lf 79173159387152) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044953874296258696) (lf 774711503206318120) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 17114718443) (lf 127552476479496) (lf 17114718443) (lf 17114718443))) (node (node (lf 6641530511650192507012) (lf 10469269532) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025196665124454420) (lf 9371756720948718764056) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068487) (lf 1008900880974118956) (lf 135804653068487) (lf 135804653068487)) (node (lf 14020088509751603462204) (lf 108861583835156) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 118758396592166) (lf 7158066364012550996100)) (node (lf 120958896808076) (lf 12885426211) (lf 120958896808076) (lf 120958896808076)) (node (lf 1548467) (lf 98966515908636) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 1080962874937835572) (lf 1876163) (lf 1876163))) (node (node (lf 110512261111941) (lf 3318163) (lf 110512261111941) (lf 110512261111941)) (node (lf 1384489) (lf 7895909104260166680592) (lf 1384489) (lf 1384489)) (node (lf 11953940565910847266882) (lf 783713204902936606) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 128108474212521) (lf 13422788680) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671480971) (lf 864780748316999696) (lf 10671480971) (lf 10671480971)) (node (lf 25841409253391) (lf 7379400274593406222360) (lf 25841409253391) (lf 25841409253391)) (node (lf 14899789966) (lf 8265042157312772997160) (lf 14899789966) (lf 14899789966)) (node (lf 16175177961) (lf 127552476479496) (lf 16175177961) (lf 16175177961))) (node (node (lf 47832447049751) (lf 86867056287774) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 8855337958876459368472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332425) (lf 11543740460) (lf 53332287332425) (lf 53332287332425)) (node (lf 17047486656) (lf 101165136543766) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 127556503011396) (lf 13221568645)) (node (lf 352291) (lf 1597524) (lf 352291) (lf 352291)) (node (lf 8389107741) (lf 900805693018800156) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 8265105215404137693238) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3228009) (lf 11476787339) (lf 11476787339)) (node (lf 128104447402121) (lf 756683907872915472) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486466154191170060422) (lf 9371765731446508404766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930667) (lf 17046683732) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 79724123619464) (lf 774708756306296856) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071952929991475342) (lf 9371657641756916432920) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 9372026945722454507560) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 8707908112678497615880) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782210711) (lf 774711505823563816) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 131951596797976) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 105564793733166) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 101166210285606) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79187223900077411688054791) (lf 3260741) (lf 135256305746036) (lf 79187223900077411688054791)) (node (lf 95119098552453) (lf 1144037463741677664) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 8855446047466539712540) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 109964048269376) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049483) (lf 3228021) (lf 95118293049483) (lf 95118293049483)) (node (lf 7181033515) (lf 8855247882485865283600) (lf 7181033515) (lf 7181033515)) (node (lf 7047159881) (lf 86869740781598) (lf 7047159881) (lf 7047159881)) (node (lf 62129856929839) (lf 16107143280) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 15944596496389) (lf 1144021517937393688) (lf 15944596496389) (lf 15944596496389)) (node (lf 16308920467) (lf 7379481339386699038744) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003799) (lf 810742499248603180) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798732086116386390070) (lf 127552879132686) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 48932092846101) (lf 819750800632234030) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772813337) (lf 711654511353249820) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810589) (lf 11677958190) (lf 1810589) (lf 1810589)) (node (lf 3375377) (lf 130854232637496) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 101166076067876) (lf 1204357)) (node (lf 972878684850667656) (lf 864791188308672547) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495992472) (lf 8264925057125391384604) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1585320401457348696) (lf 1008905279020630068) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 79791760605869320014209028) (lf 3359063) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 96218610196615) (lf 684626313834856464) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575609) (lf 7379472335485979164702) (lf 12953575609) (lf 12953575609)) (node (lf 16577781927) (lf 12885917760) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961376916589078724614) (lf 3383707) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130303739125925) (lf 9371909838938003128336) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832672909) (lf 95668786282536) (lf 14832672909) (lf 14832672909)) (node (lf 16040911023) (lf 6789140484234552836104) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733704834072708) (lf 107212853706780) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 100065759117336) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 1144008871808499756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884026638398) (lf 9002839851673342902292) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 8560118003799113007142) (lf 2483101701)) (node (lf 1288081172555022350) (lf 105561438314560) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1466539) (lf 7896026204447548293148) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 1144013269855338548) (lf 1892547) (lf 1892547))) (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833174537) (lf 9371648630159615164432) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490495621) (lf 7379508364282998194206) (lf 13490495621) (lf 13490495621)) (node (lf 8855486620552901755048) (lf 1080981565829988436) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11745222791) (lf 963877532305375248) (lf 11745222791) (lf 11745222791)) (node (lf 11142328850567594852390) (lf 85772107743256) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7584096329) (lf 1008898681950863400) (lf 7584096329) (lf 7584096329)) (node (lf 7718199347) (lf 7969876220142187741192) (lf 7718199347) (lf 7718199347))) (node (node (lf 118207768879251) (lf 963857187447791646) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508503) (lf 10201235480) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691760790363645214744) (lf 810743596075876398) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162371) (lf 134150485868566) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 118760544075846) (lf 11074183301)) (node (lf 1400995) (lf 139646433132611) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 9371846795140289593372) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 8855446061760190873654) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957888523) (lf 3195245) (lf 24740957888523) (lf 24740957888523)) (node (lf 128105521160329) (lf 774698306382430224) (lf 128105521160329) (lf 128105521160329)) (node (lf 40136939708425) (lf 105563719991326) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792429613) (lf 1008923972597448790) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1543675923) (lf 819744752580083736) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 6420241640352802766872) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 783720898799976492) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676543674628493180980) (lf 1146892) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7896026205551489900690) (lf 11275624488) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015642742935) (lf 139648178307096) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 1008901980485746734) (lf 1810643) (lf 1810643)) (node (lf 3490055) (lf 1605700) (lf 3490055) (lf 3490055)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 8560262135479863541828) (lf 13355786375)) (node (lf 99517413499013) (lf 131954482577520) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 131951865233436) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 1008911876090396736) (lf 7047274567) (lf 7047274567))) (node (node (lf 95117487743109) (lf 3211639) (lf 95117487743109) (lf 95117487743109)) (node (lf 15772000427) (lf 819734302656217104) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 117658348077086) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438291503) (lf 78074452492296) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801155093) (lf 878296495806578716) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579221) (lf 8855220865286147522584) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151126) (lf 8264961094718503436332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805995245751) (lf 82473304375316) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10330573028832560988180) (lf 963865988708352046) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542185) (lf 7895963154052764991516) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338079) (lf 100067638165556) (lf 6510338079) (lf 6510338079)) (node (lf 3277077) (lf 127556503011396) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 134151425392676) (lf 1204359)) (node (lf 1279072873654419468) (lf 12214362166) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 516157) (lf 9371729701549977747484) (lf 516157) (lf 516157)) (node (lf 843877) (lf 1144013269855010868) (lf 843877) (lf 843877))) (node (node (lf 92919001325703) (lf 3539287) (lf 92919001325703) (lf 92919001325703)) (node (lf 100617059360903) (lf 9371630615761105649680) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 94568603549726) (lf 581699) (lf 581699)) (node (lf 108807456308923179341512744) (lf 13422461000) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956875) (lf 3506559) (lf 9731956875) (lf 9731956875)) (node (lf 130304812884109) (lf 9372026932528314974224) (lf 130304812884109) (lf 130304812884109)) (node (lf 14765555852) (lf 98967321215016) (lf 14765555852) (lf 14765555852)) (node (lf 62129856946281) (lf 91268592222216) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 30238650343447) (lf 783715955963707422) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025317) (lf 7896071238244798824472) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 963864886579478572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114718399) (lf 1228822) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 4630618117) (lf 3506479) (lf 118759604551736) (lf 4630618117)) (node (lf 104464276177038) (lf 13423108168) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362575917) (lf 9371765730346996776988) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 8265042165009354391606) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793297612932) (lf 3195235) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57728185999397) (lf 7084261372214724771856) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736542807803314182) (lf 8855247890182446678046) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449976939) (lf 1080987063388209236) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 9664225296) (lf 9346855575561) (lf 9346855575561)) (node (lf 96218744414351) (lf 6641539518842936737816) (lf 96218744414351) (lf 96218744414351)) (node (lf 184725470445640) (lf 1144006672785244200) (lf 184725470445640) (lf 184725470445640)) (node (lf 16577880243) (lf 9076680864566774104072) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834823) (lf 10940039198) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633159703) (lf 8855401009271242670104) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441666201) (lf 9371756733043346669614) (lf 119311441666201) (lf 119311441666201)) (node (lf 3227907) (lf 1343524) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3440961) (lf 134153707094086) (lf 1105927)) (node (lf 24741763391493) (lf 14362894422) (lf 24741763391493) (lf 24741763391493)) (node (lf 1564735) (lf 10469670940) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 131953610063926) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957888517) (lf 3211631) (lf 24740957888517) (lf 24740957888517)) (node (lf 8560118005452542083208) (lf 6715398548333900709904) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964745) (lf 8265042151815214858270) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057873069) (lf 9372026971011221946454) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161191059) (lf 10939990040) (lf 14161191059) (lf 14161191059)) (node (lf 3691405331) (lf 7895981166252251250712) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632852) (lf 783720901484331052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416615604) (lf 134149814779916) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1253401) (lf 900814488306475052) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 6641539521041959993372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 8265105211006091182126) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 1933420) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 8707908146763358076998) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 17046986878) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 1144000075715805212) (lf 12819292319) (lf 12819292319)) (node (lf 7986798663) (lf 1144019866924777536) (lf 7986798663) (lf 7986798663))) (node (node (lf 11611021453) (lf 3342711) (lf 11611021453) (lf 11611021453)) (node (lf 8633859947400709554314) (lf 864770298930003984) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 1008893186271871006) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203907735787) (lf 82472499068936) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980840614172431630340) (lf 864780749122306076) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412501) (lf 7084360455804573614104) (lf 64324987412501) (lf 64324987412501)) (node (lf 122610110881991) (lf 864785692092792876) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144050111280365782) (lf 101165002326036) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 101715094462613) (lf 95668451377198) (lf 101715094462613) (lf 101715094462613)) (node (lf 11511025036863824265240) (lf 9371702679952213475356) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101321431) (lf 7896071253637961613364) (lf 15101321431) (lf 15101321431)) (node (lf 3375385) (lf 129755660517446) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 548871) (lf 3391773) (lf 130856380121176) (lf 548871)) (node (lf 101715094446217) (lf 98966985932852) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 8855211860285916020764) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114587351) (lf 9371810779537410097204) (lf 17114587351) (lf 17114587351))) (node (node (lf 40133852274697) (lf 3244369) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628003282983) (lf 139651063988348) (lf 56628003282983) (lf 56628003282983)) (node (lf 1581121) (lf 7379454321087469649950) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 9371909865326282195008) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 3391869) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 900799098633388048) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296258756) (lf 1144001175227432990) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 17114734831) (lf 107761266884616) (lf 17114734831) (lf 17114734831))) (node (node (lf 99516339658901) (lf 1008895937198424092) (lf 99516339658901) (lf 99516339658901)) (node (lf 93089501971846011145191444) (lf 8855247886883911794712) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164807) (lf 109962706092076) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711436585663037500) (lf 134150351650836) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1597579) (lf 3326247) (lf 9003056033251550101540) (lf 1597579)) (node (lf 103364630315148) (lf 963875879145463872) (lf 103364630315148) (lf 103364630315148)) (node (lf 417835) (lf 7896017197248293535772) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 123157382692916) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499205) (lf 3440987) (lf 110510650499205) (lf 110510650499205)) (node (lf 8486285992611741450374) (lf 6715317483540607893520) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 7895990176750040891422) (lf 1728707) (lf 1728707)) (node (lf 128108608430249) (lf 1008916276016054344) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671497359) (lf 774708755769425936) (lf 10671497359) (lf 10671497359)) (node (lf 8707709974640019669132) (lf 6420169582758764707864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040648847) (lf 105564391079976) (lf 16040648847) (lf 16040648847)) (node (lf 132507192107241) (lf 101164197019656) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47830836371475) (lf 864777994370547742) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759956) (lf 9371810764144247308312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 131952938975276) (lf 53332287348809) (lf 53332287348809)) (node (lf 16175079617) (lf 134150485868566) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 135252279214136) (lf 9463472261)) (node (lf 1335331) (lf 688163) (lf 1335331) (lf 1335331)) (node (lf 8389107765) (lf 105563585773596) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 12214501430) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885804043) (lf 3424615) (lf 2885804043) (lf 2885804043)) (node (lf 128104447402149) (lf 9371657637358869921808) (lf 128104447402149) (lf 128104447402149)) (node (lf 118210990497927) (lf 8264961087021922041886) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 131949717749844) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 1144021517400522768) (lf 79724190736521) (lf 79724190736521)) (node (lf 131404458745999) (lf 8855148807692109463576) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 1008898683830009896) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415221) (lf 9076689871766028861448) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782145171) (lf 107212987924510) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 123155503644696) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008925627905540248) (lf 9371765740242601426990) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 130857453863016) (lf 4764852231)) (node (lf 88255274414891845003001860) (lf 15033172035) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 117658213859356) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 900825484228100160) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720907) (lf 3342703) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020251147) (lf 9371729694952907980816) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745221) (lf 1008893184392724510) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676909) (lf 15033401440) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 107212585271320) (lf 1220629) (lf 1220629)) (node (lf 16308936883) (lf 9371720692151699734552) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254343) (lf 8264952087519248678956) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975162455) (lf 1163278) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 48932092846103) (lf 11544059948) (lf 48932092846103) (lf 48932092846103)) (node (lf 1515577) (lf 7895918118056491204636) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 1008901982364893230) (lf 8389369885) (lf 8389369885)) (node (lf 3211535) (lf 118759604551736) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 7969741127546529169444) (lf 77978150488493595035746308)) (node (lf 828746454143238280) (lf 12080144436) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973658265) (lf 6641611578635998052380) (lf 101716973658265) (lf 101716973658265)) (node (lf 17114587295) (lf 900818889842688052) (lf 17114587295) (lf 17114587295))) (node (node (lf 79791760605864921497911300) (lf 3424597) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 6641512492847125954576) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175926223028284) (lf 9371702681051725103134) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911047) (lf 131954281152576) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603766799) (lf 3506557) (lf 25840603766799) (lf 25840603766799)) (node (lf 11068532865973856059404) (lf 1143993478645710864) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044953874296242312) (lf 9371720700947792756776) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943791) (lf 129751499767816) (lf 16040943791) (lf 16040943791))) (node (node (lf 702645114753925252) (lf 10940022812) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93091568025198314593222676) (lf 819738700702728216) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653068439) (lf 1080958476085788716) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089087) (lf 118757188632596) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3375405) (lf 127554489745446) (lf 1089541)) (node (lf 990895282651824268) (lf 12886237248) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1548459) (lf 810733703155580956) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 9372026952319524274228) (lf 1876131) (lf 1876131))) (node (node (lf 92919001391241) (lf 3375457) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833174565) (lf 8855139796094808195088) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940559313576148996) (lf 9371729702649489375262) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789159081) (lf 139651399532616) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11745222795) (lf 864770297789153296) (lf 11745222795) (lf 11745222795)) (node (lf 61026049810471) (lf 702645110390882328) (lf 61026049810471) (lf 61026049810471)) (node (lf 15973531790) (lf 8855337967672552390696) (lf 15973531790) (lf 15973531790)) (node (lf 132507124990184) (lf 130851011411976) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 84023517546404981246148614) (lf 107212987596830) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 109961363914776) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 139649520484396) (lf 53332287332377) (lf 53332287332377)) (node (lf 139654084690112) (lf 107762206408726) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 129755526299716) (lf 10000375941)) (node (lf 417827) (lf 10939760724) (lf 417827) (lf 417827)) (node (lf 12953559221) (lf 8265042150715703230492) (lf 12953559221) (lf 12953559221)) (node (lf 7852630117) (lf 117659958689846) (lf 7852630117) (lf 7852630117))) (node (node (lf 93468018966667) (lf 3309929) (lf 93468018966667) (lf 93468018966667)) (node (lf 101716168319113) (lf 92368640737296) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 864777995511398430) (lf 1646665) (lf 1646665)) (node (lf 68726792478765) (lf 139646433460308) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731948684) (lf 783715955561054232) (lf 9731948684) (lf 9731948684)) (node (lf 1071961176664260750) (lf 7379454317788934766616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771729391762) (lf 11275305000) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 64328208916533) (lf 9003056017858387312648) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 118209782145159) (lf 819747502097350696) (lf 118209782145159) (lf 118209782145159)) (node (lf 100617327796375) (lf 1080947481775046680) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 864786794288775214) (lf 778323) (lf 778323)) (node (lf 3482023) (lf 118758396592166) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 7969885260326791331908) (lf 9597689991)) (node (lf 125905692598437) (lf 16107462768) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 123155772080156) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041038983332) (lf 900825486912454720) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10537246859) (lf 3277173) (lf 10537246859) (lf 10537246859)) (node (lf 90068884478223274941366282) (lf 98965710602256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973286921) (lf 1144001175227105310) (lf 5973286921) (lf 5973286921)) (node (lf 62129856897071) (lf 139654083887216) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29139004497941) (lf 734173611149213724) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 783709903683698712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 9371756731943835041836) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798700558169410289718) (lf 129751902421006) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48932092846089) (lf 864786796906020910) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558569) (lf 9371657643955939688476) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 139649654702126) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 134152767569976) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 118758262374436) (lf 1335429)) (node (lf 972878684850651272) (lf 864791194952532022) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 833265998702641304) (lf 8855220867485170778140) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101321433) (lf 1080962874132299828) (lf 15101321433) (lf 15101321433))) (node (node (lf 84122371432583) (lf 3408215) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005338443943) (lf 8855121781696298680336) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559225) (lf 774706002963824670) (lf 12953559225) (lf 12953559225)) (node (lf 15503777959) (lf 139650862661696) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448974183116652550) (lf 3408255) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130303739125901) (lf 123154966773776) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906414733) (lf 9371729708147047514152) (lf 15906414733) (lf 15906414733)) (node (lf 17114718383) (lf 7969732104954111623176) (lf 17114718383) (lf 17114718383))) (node (node (lf 810733705035423876) (lf 1144003926019784732) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 103916265447589) (lf 9371765728147973521432) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 8265105209906579554348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093884494345342271550) (lf 9076689878363098628116) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 8560262118987189125158) (lf 4630585349)) (node (lf 1288081174635470870) (lf 1144019869408149568) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 104466222563498) (lf 8264961085922410414108) (lf 104466222563498) (lf 104466222563498)) (node (lf 1892515) (lf 864791189650931766) (lf 1892515) (lf 1892515))) (node (node (lf 6198790635083801870468) (lf 3514795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728185999399) (lf 6346391609265000529936) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026930679425286276) (lf 810734799982854174) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1049465172316979368) (lf 14362001492) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11745353871) (lf 1008895936393117712) (lf 11745353871) (lf 11745353871)) (node (lf 11142328842320922066958) (lf 702645113075236888) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510157841) (lf 1080956277062533160) (lf 6510157841) (lf 6510157841)) (node (lf 16577896691) (lf 8560172030501967134728) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301511) (lf 963877533244899358) (lf 87421443301511) (lf 87421443301511)) (node (lf 30239992635415) (lf 83571205898264) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691792317210304249880) (lf 8264952088618760306734) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3187075) (lf 135249997512726) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 127556637229126) (lf 13221666949)) (node (lf 1466531) (lf 1080981571400237142) (lf 1466531) (lf 1466531)) (node (lf 12685058205) (lf 963856087936303132) (lf 12685058205) (lf 12685058205)) (node (lf 7852564517) (lf 123157516910646) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559941) (lf 3244397) (lf 15944059559941) (lf 15944059559941)) (node (lf 828755251310133384) (lf 8855211853688846254096) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5973286983) (lf 864777998195752990) (lf 5973286983) (lf 5973286983)) (node (lf 13429788193594314408036) (lf 9371954913417183887446) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3422724115) (lf 89620398899224) (lf 3422724115) (lf 3422724115)) (node (lf 3691421747) (lf 6641602569237720039448) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 7895990184446622285868) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443654372) (lf 101164465455116) (lf 16443654372) (lf 16443654372))) (node (node (lf 7896026202252887867526) (lf 1144006675268616232) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 1143997876692549656) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827027) (lf 11677630510) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 1622086) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 8707908145663846449220) (lf 10134610055)) (node (lf 125906229502117) (lf 1335420) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 1080949680798302236) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 1080969471202066496) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731940485) (lf 3252619) (lf 9731940485) (lf 9731940485)) (node (lf 11745452171) (lf 100065222246416) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 9371909846634584522782) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503521126143666995246) (lf 81372987424776) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 29139004465157) (lf 783715955829489692) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864371) (lf 95667712540696) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441748167) (lf 100067101294636) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310323415) (lf 90169885884436) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10330573028832560988168) (lf 1008901984982138926) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542169) (lf 8264898035527627112476) (lf 35737953542169) (lf 35737953542169)) (node (lf 8523604055) (lf 819754096549871668) (lf 8523604055) (lf 8523604055)) (node (lf 3162391) (lf 134153572876356) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 8560118002699601379364) (lf 1335431)) (node (lf 1279072875734867988) (lf 13087719478) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 499763) (lf 6715425576528734748700) (lf 499763) (lf 499763)) (node (lf 876647) (lf 8855401024664405458996) (lf 876647) (lf 876647))) (node (node (lf 110511187370119) (lf 3178841) (lf 110511187370119) (lf 110511187370119)) (node (lf 127005875364007) (lf 5829873768000938803216) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 774706005648179230) (lf 614467) (lf 614467)) (node (lf 13282160193960348811304) (lf 109959484964936) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 87420906365063) (lf 3539327) (lf 87420906365063) (lf 87420906365063)) (node (lf 846771849111306380) (lf 9664692240) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15839297676) (lf 8264961092519480180776) (lf 15839297676) (lf 15839297676)) (node (lf 7584211053) (lf 6789149491433807593480) (lf 7584211053) (lf 7584211053))) (node (node (lf 47830836387863) (lf 810737553727979550) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025301) (lf 8265006119719660945432) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 9371909854331165917228) (lf 1777753) (lf 1777753)) (node (lf 1148553160883421374) (lf 108861718052886) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 127555697705016) (lf 2483200005)) (node (lf 122056462221454) (lf 13422362691) (lf 122056462221454) (lf 122056462221454)) (node (lf 4362575901) (lf 7379562406379015110684) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 109963377180726) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399558) (lf 3228003) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 711647911599128592) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821732469624815622) (lf 98966650126366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742763) (lf 15033172052) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973581) (lf 13087408144) (lf 1140973581) (lf 1140973581)) (node (lf 131403384971431) (lf 6715326495137909162008) (lf 131403384971431) (lf 131403384971431)) (node (lf 184724396507152) (lf 117659019165736) (lf 184724396507152) (lf 184724396507152)) (node (lf 16309182643) (lf 7969885227341442498568) (lf 16309182643) (lf 16309182643))) (node (node (lf 118207768879239) (lf 10603749406) (lf 118207768879239) (lf 118207768879239)) (node (lf 93694038668630720082395158) (lf 117657945423896) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622395033) (lf 7084369475098456277038) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260675) (lf 101166076067876) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 127557845188696) (lf 2617319431)) (node (lf 55528357437477) (lf 117660831416406) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592311) (lf 85770229153820) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 9372026953419035902006) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887580933094851559428) (lf 3244399) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1044936279962468488) (lf 783705505637187600) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259986953) (lf 109961766567966) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726061) (lf 14362312790) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013723795) (lf 10201096216) (lf 12013723795) (lf 12013723795)) (node (lf 7717969971) (lf 8264916047727113371672) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400518164) (lf 7084360466799689891884) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443539636) (lf 91268860657676) (lf 16443539636) (lf 16443539636))) (node (node (lf 13745439023113) (lf 94563637493795) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 6715326497336932417564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 8855401021365870575662) (lf 8389402717) (lf 8389402717)) (node (lf 3178765) (lf 1949806) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 8707908156658962727000) (lf 13355901063)) (node (lf 8412526037914533249156) (lf 17046683715) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325175) (lf 6346436652957855711262) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 8265105220901695832128) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 105562780467216) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 9371954882630858309662) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194347) (lf 90169080578056) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321931657363) (lf 900827138327379996) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638464533) (lf 7379508360984463310872) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 8265006130714777223212) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144050111280365750) (lf 107762072190996) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 119307280507029) (lf 1144009973803499566) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719541) (lf 6641602571436743295004) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843423) (lf 8265006135112823734324) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 134153707094086) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155659) (lf 3440925) (lf 134154915053656) (lf 155659)) (node (lf 119307280490633) (lf 963869282075574307) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107875993) (lf 94568469331996) (lf 101717107875993) (lf 101717107875993)) (node (lf 14967038111) (lf 900818887158333492) (lf 14967038111) (lf 14967038111))) (node (node (lf 40134926016521) (lf 3293521) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239724199943) (lf 5756068777307456864272) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047702584) (lf 8264898036627138740254) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 123158187999296) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 11068316684945203691532) (lf 1080943082922999824) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 972888033719779464) (lf 774711500521963560) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203907735727) (lf 108860778528776) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516071190661) (lf 1080953531236483100) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 98966247473176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 900814491796176940) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436585662906428) (lf 101165002326036) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 1335443) (lf 3457321) (lf 101166210285606) (lf 1335443)) (node (lf 120956816359564) (lf 1008911880586788928) (lf 120956816359564) (lf 120956816359564)) (node (lf 1414164371881738282) (lf 8264952078723155656732) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1925349) (lf 1008905280899776564) (lf 1925349) (lf 1925349))) (node (node (lf 92919001325701) (lf 3490139) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486322021408760414342) (lf 7379400270195359711248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 8264925058224903012382) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 9371954905720602493000) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745239183) (lf 878296495001272336) (lf 11745239183) (lf 11745239183)) (node (lf 1062952877763625100) (lf 6641530511643681980440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040845455) (lf 9371810772940340330536) (lf 16040845455) (lf 16040845455)) (node (lf 16175194349) (lf 107761266884616) (lf 16175194349) (lf 16175194349))) (node (node (lf 30238650327047) (lf 900809546275553310) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002839869819446395028) (lf 900803493995544600) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348761) (lf 1080958476891324460) (lf 53332287348761) (lf 53332287348761)) (node (lf 17047617760) (lf 135249997512726) (lf 17047617760) (lf 17047617760)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 108864805060676) (lf 10000343173)) (node (lf 303139) (lf 1335380) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 864776898684125212) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 100063880314934) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335497) (lf 6420223621556246741008) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503909063) (lf 100066161770526) (lf 15503909063) (lf 15503909063)) (node (lf 130857723322538) (lf 1144046255204073556) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 79724123619464) (lf 734172511369134104) (lf 79724123619464) (lf 79724123619464)) (node (lf 855780147877691534) (lf 86871619387416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 9371954888128416448552) (lf 16309215443) (lf 16309215443)) (node (lf 68727329300565) (lf 8560262102494514708488) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 100615985488007) (lf 1144003926154002462) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 1008889887736987672) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866572952) (lf 864786791604420654) (lf 123159866572952) (lf 123159866572952)) (node (lf 3375365) (lf 134151425392676) (lf 3375365) (lf 3375365)))) (node (node (node (lf 2617434119) (lf 3195205) (lf 135255500439656) (lf 2617434119)) (node (lf 88255274414894044026257412) (lf 15033983072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 963856090486456348) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 8265042170506912530496) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743115) (lf 3457393) (lf 95117487743115) (lf 95117487743115)) (node (lf 7181017131) (lf 7379508356586416799760) (lf 7181017131) (lf 7181017131)) (node (lf 48933166948361) (lf 1080950779504394270) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080994218402152620) (lf 139653010145376) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 29139004465171) (lf 1144003925751349272) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 6641611576436974796824) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 8855247897879028072492) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975162423) (lf 101164599672846) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 31337759285257) (lf 11543273516) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558581) (lf 8264852999531353325596) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843421) (lf 9371954891426951331886) (lf 1843421) (lf 1843421)) (node (lf 3244303) (lf 127555697705016) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 8560036937906308562980) (lf 1106053)) (node (lf 972861642219094152) (lf 13087703092) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288604825) (lf 783712102706954268) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843297) (lf 9371846808334429126708) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869319544422404) (lf 3490133) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 6715299469142098378768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028280) (lf 6641602572536254922782) (lf 175926223028280) (lf 175926223028280)) (node (lf 16040911015) (lf 1080969472007602240) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603750411) (lf 3539325) (lf 25840603750411) (lf 25840603750411)) (node (lf 11068532865973856010252) (lf 117657408552976) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1486246156182241290) (lf 7084333443002902364200) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 17114718439) (lf 134149546344456) (lf 17114718439) (lf 17114718439))) (node (node (lf 810733705035423890) (lf 10469531676) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101716973740197) (lf 7896026202248525037592) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 11543412780) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884563640382) (lf 127553281785876) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 872488965) (lf 3391789) (lf 134151559610406) (lf 872488965)) (node (lf 1302559) (lf 12885450816) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 9371756723147742019612) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 12080611380) (lf 1925351) (lf 1925351))) (node (node (lf 110511187435657) (lf 3408225) (lf 110511187435657) (lf 110511187435657)) (node (lf 22542605918217) (lf 85771570872336) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 6715425577628246376478) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110461640) (lf 1144024264971616328) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96217938911367) (lf 79170474631184) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049777679) (lf 7895909108658213191704) (lf 61026049777679) (lf 61026049777679)) (node (lf 15973728398) (lf 109962437656616) (lf 15973728398) (lf 15973728398)) (node (lf 7986913395) (lf 134149546344456) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301523) (lf 963857187447529502) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 1008889885857841176) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972287513) (lf 1144008871808827436) (lf 48933972287513) (lf 48933972287513)) (node (lf 139654084690112) (lf 118757322850326) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 130855037943876) (lf 11074117765)) (node (lf 1351843) (lf 8322187331) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 109961632350236) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 963870384137617462) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 128105521160357) (lf 6641602564839673528336) (lf 128105521160357) (lf 128105521160357)) (node (lf 4899528773) (lf 8265006123018195828766) (lf 4899528773) (lf 4899528773)) (node (lf 68727060930661) (lf 8855446079352376918102) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731948680) (lf 810731499300347928) (lf 9731948680) (lf 9731948680)) (node (lf 1071961176664227982) (lf 8264898033328603856920) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610181) (lf 139649252048936) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798452) (lf 9076842994153359736840) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6715326495144419672198) (lf 864783498371137576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418983) (lf 9372026936926361485336) (lf 135801968418983) (lf 135801968418983)) (node (lf 1558297154291384394) (lf 109962840309806) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3514795) (lf 127554489745446) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 8707755023276515573828) (lf 10134560903)) (node (lf 99517145063557) (lf 16107044931) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341855) (lf 1008892086760243228) (lf 8523341855) (lf 8523341855)) (node (lf 7449944167) (lf 9371846814931498893376) (lf 7449944167) (lf 7449944167))) (node (node (lf 11610988683) (lf 3309941) (lf 11610988683) (lf 11610988683)) (node (lf 11745468587) (lf 810727106085814288) (lf 11745468587) (lf 11745468587)) (node (lf 7047028745) (lf 8265105202209998159902) (lf 7047028745) (lf 7047028745)) (node (lf 69826572574767) (lf 1144046255204171888) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46731190542357) (lf 878288799225069596) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 7895990173451506008088) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 7084369473998944649260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421719) (lf 134149948997646) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10330428896601853558792) (lf 864786790463569966) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558553) (lf 6641584557038233780252) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338135) (lf 1144009971320455214) (lf 6510338135) (lf 6510338135)) (node (lf 3457297) (lf 108864805060676) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 127554355527716) (lf 1597573)) (node (lf 1286173) (lf 864791188510081078) (lf 1286173) (lf 1286173)) (node (lf 864792845495894168) (lf 95667980976156) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101305049) (lf 12080283700) (lf 15101305049) (lf 15101305049))) (node (node (lf 92918464454791) (lf 3424599) (lf 92918464454791) (lf 92918464454791)) (node (lf 100616656707719) (lf 83572547584016) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624304824) (lf 7895981169550786134046) (lf 106115624304824) (lf 106115624304824)) (node (lf 62129453998121) (lf 1144019866925105216) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 87420906365067) (lf 3441023) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812884133) (lf 131951059927056) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906611341) (lf 7084360464600666636328) (lf 15906611341) (lf 15906611341)) (node (lf 9372026984762366017710) (lf 8560027915313891016712) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1237015) (lf 1144021518205829148) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 7379562404179991855128) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 8855401020266358947884) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783983) (lf 9002983966861419020308) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1409392645) (lf 3408175) (lf 9003056034351061729318) (lf 1409392645)) (node (lf 1288081174635470862) (lf 109956800512067) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1548349) (lf 100066027552796) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 8265006136212335362102) (lf 1990891) (lf 1990891))) (node (node (lf 7379382255801213173892) (lf 3539297) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 6420178585559972954128) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 7896017198347805163550) (lf 1630279) (lf 1630279)) (node (lf 1080992019110232232) (lf 117656066375764) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 6420178585566483398790) (lf 9663963152) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11142328850567594852366) (lf 9371648634557661675544) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583899665) (lf 11274977320) (lf 7583899665) (lf 7583899665)) (node (lf 16443662547) (lf 8707745983091911983112) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985504407) (lf 1008895937332641822) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633258023) (lf 1143997876692221976) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622509769) (lf 98967723868206) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195139) (lf 7969822184643240591382) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 129755660517446) (lf 13221798021)) (node (lf 1351717) (lf 14362632278) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 1008892084881096732) (lf 12684992669) (lf 12684992669)) (node (lf 6778560549) (lf 1008906380411404342) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740152582149) (lf 3342701) (lf 24740152582149) (lf 24740152582149)) (node (lf 1044936279962468516) (lf 94567664025616) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047028807) (lf 9371810767442782191646) (lf 7047028807) (lf 7047028807)) (node (lf 13429734148749317144620) (lf 131955757547606) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10134659219) (lf 963859940656201752) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 7084324427007554584600) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632900) (lf 8264925065921484406828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416615604) (lf 118756651761676) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7896026205551489900678) (lf 819749701120606252) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 6198817663272125448220) (lf 135801968320663) (lf 135801968320663)) (node (lf 14899970258) (lf 95665833803822) (lf 14899970258) (lf 14899970258)) (node (lf 3227913) (lf 1769560) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 9076843027138708570180) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 1015875) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114341567) (lf 10469998620) (lf 17114341567) (lf 17114341567)) (node (lf 7986864231) (lf 12885590080) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293082253) (lf 3277175) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772016811) (lf 819734305340571664) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 8855446048566051340318) (lf 128107668906183) (lf 128107668906183)) (node (lf 13503584177088541573166) (lf 81372987424776) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 46731190509573) (lf 810737553593761820) (lf 46731190509573) (lf 46731190509573)) (node (lf 29140480991253) (lf 783709906368053272) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415315) (lf 819749698503360556) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310323383) (lf 91269397528596) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10330573028832560971784) (lf 11678277678) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339638497305) (lf 92369446043676) (lf 31339638497305) (lf 31339638497305)) (node (lf 6376054815) (lf 7379562419573154644020) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 118760544075846) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 9002902910864219226148) (lf 1597575)) (node (lf 1279072875734867980) (lf 100066497888310) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 499755) (lf 7084360458003596869660) (lf 499755) (lf 499755)) (node (lf 843843) (lf 117659824472116) (lf 843843) (lf 843843))) (node (node (lf 110512261111943) (lf 3277145) (lf 110512261111943) (lf 110512261111943)) (node (lf 127005338427527) (lf 6346382602065745772560) (lf 127005338427527) (lf 127005338427527)) (node (lf 680003) (lf 9371720695450234617886) (lf 680003) (lf 680003)) (node (lf 13282160193960214593576) (lf 1144024264971288648) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 96216999387271) (lf 1335363) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062952877763674276) (lf 139647641436176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15839494284) (lf 100066832859176) (lf 15839494284) (lf 15839494284)) (node (lf 7584211049) (lf 7969741112153366380552) (lf 7584211049) (lf 7584211049))) (node (node (lf 47830433718279) (lf 878300893987373086) (lf 47830433718279) (lf 47830433718279)) (node (lf 103915996881045) (lf 8855301930079440338968) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 123156845821996) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114734817) (lf 118757322850326) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 4630683653) (lf 3326259) (lf 129754720993336) (lf 4630683653)) (node (lf 122058542669974) (lf 13423370312) (lf 122058542669974) (lf 122058542669974)) (node (lf 8389140541) (lf 864776895999770652) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 963870381587464246) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399556) (lf 3260771) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57728185999369) (lf 8855148803294062952464) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430052551) (lf 810734802667208734) (lf 14430052551) (lf 14430052551)) (node (lf 7449960523) (lf 123153624596564) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140973577) (lf 107212048400400) (lf 1140973577) (lf 1140973577)) (node (lf 131403384971407) (lf 7084261376612771282968) (lf 131403384971407) (lf 131403384971407)) (node (lf 184725470248976) (lf 9371909852132142661672) (lf 184725470248976) (lf 184725470248976)) (node (lf 1108019665060905138) (lf 8560181037701221892104) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118209782161559) (lf 13087522846) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 963853891463200792) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866687688) (lf 7896026214343152943150) (lf 123159866687688) (lf 123159866687688)) (node (lf 3293443) (lf 107763145932836) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 134154915053656) (lf 4764803079)) (node (lf 29140078338053) (lf 1144031966183538774) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592303) (lf 1144000075715477532) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 12214829110) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887652990688889487364) (lf 3260783) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1044936279962452104) (lf 7895990169053459496976) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5973286981) (lf 900806795214782494) (lf 5973286981) (lf 5973286981)) (node (lf 16175177957) (lf 139652339056726) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 13087473688) (lf 14161207443) (lf 14161207443)) (node (lf 92487031301390908245950482) (lf 8855211858086892765208) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 7379508371979579588652) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 134149814779916) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301653) (lf 1008900885470511148) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 7084261378811794538524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 117659421818926) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 1998964) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 17047249022) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 6420223629252828135454) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 8855401031261475225664) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246853) (lf 3187075) (lf 10537246853) (lf 10537246853)) (node (lf 24741897609229) (lf 864770301614358544) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 131951999451166) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090799) (lf 91268592222216) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190675) (lf 85767544397852) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 810731501447970840) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 105564659515436) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280234678) (lf 108861583835156) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 101715094462601) (lf 819754099167117364) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974313) (lf 7379472334386467536924) (lf 101717107974313) (lf 101717107974313)) (node (lf 17114603743) (lf 8855301945472603127860) (lf 17114603743) (lf 17114603743)) (node (lf 3424537) (lf 135253218738246) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p39509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ee33d8824a3ff113c18e51fd894212d28fdc65b23f31a1435851f788e20f64215849690cb00fc2a88153095e06b443287f591fe1fd28fac3b30ed90e5e1cb8391086947ce35d86d6a3e31cec3be51ef8cba1ac28e2c687094613dc8e251cf878a10d2411c49b0776473c33f882310e947b628985d6a25316142eb43d589461a1427b9128879f0f3c1ea843490db215447d47c1920222ec31142a784a20a9a049c7c110d9024634384f30cba1ad2000c0910002024a8f5c3c9054d47a6067815090ef128443b51e7824e053a8f2c8051021478e292814e90ef015443b467f849219fc14751e18942197443bc4fd096919ee42a887722e912f624d867b0aca12f28efc48323bb183411f51db90ce21ca411c8ab104547663458797230e475e31b87168afb15f48aec5790bad166625184f522b9165e2cb85d50b3147562a884aea3a7171c25f85c0a3a3046c0a650a78942429a8e7c67b0ada12f23ecc8ab0fb1473610091cb80de02ea1f0c69100e6132a1efc3df085e0f828e4c75506ca1d623f3c8f50fcd471e31e8631238b160426551c38026003c0e751c1801e07423fbc8e10fed0eae169850301790e9e1d5842b074d46fe30184bf0b21440e03f910291e3075c70184491ab9075e21f8439087635aa0e9c1d70036074a463c3f323711dae3b588c71f8a0ae47f348c7857a0afc7de476b9e163c0c15d8efc8ce319c4323872f0d32231c47f88f10ed546f6127804f04ed46ee23085f3226946e65c383f91c0146de0ab818a8ebb1d2c62d47598eba18a43ac51b5804203b485851b3921620ce4748832a3630b8c19b51af8cd609fa8d6c0c7020946ae21491a98c0209028d3c12b005546963748528a34711e41ec51a182ae07428cfc625233b189c38b50a5a14a0cda8cdd1392315233e42a88ce84c7091c01c830504c546660ab8190a32f031c09b47838c06175a3bfc77f0c621e0a8a9c42722a6240a864d0c90bad465612882a98d260aa28c9c5e7227d4646239910ea31f1744294518d8bfa14a28c5c60b047d214e213886310a546261e08917108f23f442351878d161e5c3be51858e0a1eaa885c47f2215460e3cd84730e2d46063008618a2ff094c178802aa2fb4244207818aa2f711cc24b51798242053a8bbc01d0c8545d633f84bb893612ea476c8e111d945ce1b084348f7308043dc517180aa06328b7c2510d1e190a8b6c15f0af215328b5c5fd0a5545a6036913a9037206c48087d4910f22ac443514ba29622028b3c2ef068d45962ab91639212223647e888ca2c31c5409b852aa2bf128427f915d809612d28adc6430e72175a8acc60f0f61455e27e86aea2ab1a0c35851539226212a482c45f09111f2648287c9115e184a8a8c43d0915453e21f8784a29b1264256514b91fe21c28a4cfbb1fb20ac47e4514780de02da8a2c0730a55450e2228784a283126432484e109591f7e07187df103944fe2fe8618a27b1cdc2eb513b85de032c09b513982ae0632854c47b215144d689a8612a26f119c0cd823491df117c4775135891a44ce45988b510bd44c62fb819d046644be2b981958f96204a0c7c6130aa6087205fc18f0026065205ec0bf001e02f23dcc06f01791ede00687b90f6d44b648888ac8fff23f43ff512b89021e72894c57f0995449e065833b026d44961b083daa24701540c848ef887e1232424d0fd1091236647f88d88f831f0447750fd9202206a410c551174d1f163e28820913f238444f480fa1fa203a890c26b0055444e889880ea23f1ba41a6511d85521a3c349879ca2370944154511982ba073a88bc157039d202e2f4880aa22b04d41a65113922622b2888c135221f0bbc1a6510d881e4382885c60b026a0902884c2510d2a0aa23efc8f50fbd1fce47087f291ab23d446a51078e6a1d52882c5e70a35219e4808866a2071a5415348939226224a880c805115d20be483882ea1ff427c45750fd9226240a44cc8b51131225e3d08eea8f971f2c44b50fb8bd643e6228822aa1ef113c86a50878bd6421a87ac86712022322879c6c10dcd43c642188fd121143be1778348a1db1a1435750eb85de1b94136831e8d7318943be46b78d6e189435c50e989222432873c0cf0d924352872c68b0ef9239e0418f008f9b1f3447350c1888e4302871c911120543862278496a1bf103c24b50dd8816423a86dc3e308660d4286cc0ff0455435e1298255086943561778322a1a710b41a450d190b220164838804a19f42dc24450cd88263f42865c26908a60c72864c15f047d21064838840a18f12942eb50c58a8a15ca861c6d1061943062f290bf8da21e2285ec36121770bbc2298434a173179410e50b7a13e216285ac4552167061411450b18456089c22a8190a15f0a0c7e450ad880e084a855c5e50f0d42a60db823ea14f199c25a48b9923a218624487d18fa221823dac7b51172188a852c7932147246441cc8e9107120d64898834a143055c01542db84de0b6a84fc90712094276230848d213708dc84cc857212f244c40750959236205e45a88169223244c4885093819e0c8a848c409211f113424b508d88a60c7a845c48d211324444898856a10f040c405c45704551fb622f87cf887a123406c885f043e12463e7880a891f201448387ec8837124420d848ea10b177c21e821ca10717cc840c461046941fe1f7845d091d) (q (ReplayFast.packedGroup 6 0x13ec8a543fb8df20dfc1fd50a180ea4282931c07724c54aee22b8192a573013c0a844af8aaa12ba460c07711814ade425882d06194ad6027827aa54f19ac95352b390360992950c05325414ac63038240a55f0b1413e52878cd6015c94352ad80f60f1c15352ab89e247f2467c47121b919ce33984dd0066192c46752a98d8a0bea953c05723f900be017866f02821c7c467c8cf011915ee2bd85750bad4a9602a90a6a5130b1494452a3910a1f5a950c2cf0cbe0e6413e46f986fe4a8237bc65b0d5d187637b861d0df14a8632a8264a53f195c8a6484986c20f721fdc84907f54a7627b86b4a5371a5415240df8f661f7406f52998402451a94bc03f06fa099294ac88d10f14a4e334827ca4f349e446452918ba21652947c45321a94a360d98162a51701bc0ff80ba90df197c13d47c590de1f1413252378d0648da944c6890cbe4a1e15382a504fa42f413d52858cd609f2941c44f092e10c419152818cd609ea93fc06f03fe02d293ec04904ed49ee301852ea4f343f4132527780e613ec05c52758096140405c5273830a49c622a926f8bd608a2936c695024e0a92935cb0f162a49a62cf8b08a4cf1b8c3965265a31e146a931c3430d1e446a193c157064e4682460c343118134a601581c1026d244e4898d28a4c311ec1ee525f880a125a064c3150d860322414c83310514976309884d115d496e1b083a0a4b31a4c15252578b4e2c3a92ac2f70c85494e36280c981920bea928c4751169493e34186590e4a1ac2926c5eb247d492e34e853ea4931964358524788fa10d2922c80521094846216822a878b0f140ea4b8f8e72484244fc1e5076615a45c7486b8e721e0230dc60d048116d62f3851889cb13942a8886b10ce227c46485b50a72186a921c1eb1f85450605d8045029934a601d9140895f194c2574b4d969a34a40ce8c848d3f1a7c08a52418d0a1ad291fc451045148f623a823aa47711ec11d523986c6058a91bc7290d5d231646290128fcf17ac113469f8fce1eea34ec88510d1186e34f861b0d3948d6300823ca467198c28f51d59d4206ac71e515780e6132c312804b23f9452e03988aaa23b19748fe50f58c1a090a86dc47921b5436621983e2a187331c1f48cbca02f182c11e50098cb21c943594913a1ea1926324869a920f1a342654541a296150247fd01509d6405a45ec157117923f62ea852a91ef039401548f5922a427c86048e988f646a2470c5e9044d231e39486b6918b405c15a9008918717f429748c18d1e0a9245fc60b090609023f9c7f3001922f60e881d508f622d6305824091671a5426548ab8d0e132a432c1e110c9063e2ef818e896b128425a44ad893212b2454c2512239229e22490c2904701a441148a5890a231a451c65d22ad218e2f590d884cf091c1334265848e0992255c49909550a36124828c89cb13948ea481990c62062406c8631019213e45a884e80d722d4035488f916a22ca42ac8b5111d200645a880086bf21541af47bd90aa1ef23e1c8550f851fa642a87e88fc321543f047db90aa1f6a415c8ab10551efe45587be90eb22ac43a482791d2209a3f7c8e90fdd1a0647e8680908723f4421484d920e21323e9c9070fa521464898850908b244c42247c791c21f1a450c8e111ed20fe47a883e910b23d4442483d91fe20f23d9c8ff0f651a0646286808c47230c311487f9182188a43ec8bf0c4521ee45e86228b9f22a42e74879914a173a428c8a10b9d213e45385ce909b228c2e7450f90fe143a41fc87b0a1d20f643c850e905721f4287442790a2109a414c84f084d1f4e426842686bf20fc1af47c7907a0d7a176c82905d91ef641582ec80d71f4c03540438f8e010a006c7bd00191eee3dd800c8f671ecc00647bf8f7e00323e1c7c3001948c631b86e6a45f17a48c051c780fa471a1d5c20b07550f8625183e0a35f093c8d742638ca2098a8b6c4a522d945d60349174a45b11cc870512780ee449a17dc25305f50a9612882a485470944151427f849e09fa13ec24f04f909e6127827884f7093c13d42a184a20a82265c4a309950db612a836c8a9b12942a64277849e09da855c44b21554826304920892031a44480510980fe4422915c43308620f6a914c02b0c660a92913c1af00550c9e08b802a86430c842168326a44b1c24396522382ca084218dc31b0869475601f91d4a4430084082521f824e053290ec4f9094615fc1f0521b8ba214aa85ec4792179209642a8824895b00ec25652198c0614aa908c68b2421473602584ff2399485e360852890db1db43fcc86d0ff148563058528a36b17ac8da51eb84a247aa445c9071115475624c864923a9484e8688486895f1264257428f84920a3a908c7970ef50aa603d825107ae0aa2907c661220d483633984baa41704b401551eb8d2647aa467c7db119e1a6a904c715225544a60a981e10359162e2c59128a38b01f48e252078a46175a480c4a300fa163c26548bb8d761bd431188db120222ea003c007022912d602a84b491f716ac5d940098cee1aec3b688f311f6240442a88bb0ff2188c00481ac91a7240446947e391fe1f8a46ec8f511b9481610380470175480e412885511c921de32e88769097244c4258426913b040c0c64871840e011c05b467f88ee42422d9c87111fe22742d9467b80d219ec33f510384a2440a900c1f90175) (ReplayFast.packedGroup 6 0x9343e342ed84960bb23dec24b0f7920fe24e883e8a1f1274287482b893a20aa41ec49d1079511e2fc9446a5b311a496c541f8896507a99fc5e70a3d4a7e020929e895f178499f403f807e12ba95fc06f257d4b3e22b92cea557015495552af8cbe4abaa27c4752351450e86791428487182c121540b8cca502a940c05725014af616892bc916701fc45951af80ae46baa25c46f212e2444a25544d88ea4ec2a25c5f9288e08d43af81970b29512648787d111dd511e2378790a5fb112c2f28805213e087497e90aaa88b17840b7844b0439510e14891a2a5b317d496c54418876121aa1fc5e3274550f62fc9097122208d41d98790848711fc09a8242a87714a42eb94398d22161426554378be2184a919d2330a35202e22b880aa86b03dc9b254338bde177c309523b839648ea897d12f046950c6488878f076e212aa17c3ed08351fce06080370fe550b62fb819d046950ae0928148a853182ca13c125048144b6309912d0f2150962cf90c4a58f11e49635423836e11ec1ec5421886610ac134831ea5eb0d241a680c725e94b8622992e10745507e2f2821ea83b10c4214941b8dc60c8aa0cd4110a3d505e03b9194a8235044297541580aa4c82a09c5eb045550468cb940f80f214a2a06c26905bd43d624190f4a817013c18c827ea81314442eb540780de055c0fc81d4a80b06740d08cc6a8070e0c1325401816e02e410582d68f8b12bc1c187c4a2ef007c8bb53ff82021b9a410c1e910414a5e32b9296a7fb4ff4546816f15454ff60bc8173150d4fee87f8788a7eb013c9fa53e58cb24f92003c00703594fe63bc83e2a7ef01340a453f58cca0c6413d44bb89a612ea9f9c6790e3e13841588912a7e317e411b53ef8c8a0adc34d53ed8bca112c3c453eba132122a94dc07f2535192e42c8486805f13bc32582bd005d4fa6419885c8fe71fcc0bd53e7894614a29f2c72b0d614f8e025851aa7c3196436087250dcd4f7e34486b0858b0b1435848cd89e2132a339c05f0ce519264668648a7bb09cc18e53db8d0e14a29ecd24b22994f5e2f99112a7ab02c43568508a7a7118424553d181620b622d9c19d046512f62b285b309794a1e34a807f250d4f3e148840705b94f362d58b02a7971b6436f8642a79312942518592a78f177498e53c58bbe4b929e1c1c3039200aa9e0c5f10bbe21329dfc5c70b2d4ef617a834ca777128428c53b988f6181c0e5823ea76f177c9d153b588f606dc11d53b38c0e06e411e53b18c0e06e411f53af88f6071c11d53ad8bbe4e8c9d5d1010c254ea607f822ca22708dc187d1130c250c2e187841f06154e9e488909708de4d9c11b86e9020e14c29d2c6030a614e8e22380d9043d335e2f885f319ad4e86148834aa73f041c0a6539d812e053a9cdc57b0a554e662a285a30ab54e5e21d9354871b43c41c65395815a05421c5c42507150d3e30184c90a610d2e1a7843106954d9622a9364a727049c384834ca72302b416f538f85220f7a9b4c77926d14e36148938ba4560d2298fd31f267d4e260de8212a70f197c13f53858bd242d29c1d0890f214e062f08e9aa6ff0594470537d81f2089a9bdc83506614de634982a2a6ef15240b1537588e6437a9b9c4c90a554dc603b82a0a6df440c296536d920222cc1ed534da69a24229b5c6ef26cd4da60df83dca6cf11bc2fc8792a6cb061411253638cca09ea97ec16525f94d8623990dca3af18c48eb535f8bd244fa95bc2e3256d4d7639c854ca23f041c88f535b909620b4184483188820d541f48259070a20c418742798cca09e241dc81710754d6614183308f9b0a441a4472385c6240c485883510661f34199830905621c8a9abc0f921f54d56171830c9063210c41853538e960e229a8c709024e14ba9a7c5ff0f394d36446855aa6970a6c8d153498f7e21fa9a3c7710eee1b6e37086db0c854d160508150a687118c3c8525f88e2497a9a0c127068d4cfe222874b0f0d15ce44c8572a67b100c24b530988ae03dc112817d03060254056917f26114cee2f38618a65b03cc996533985de049c38a848106994cde1f98488a66b23041ef533384d20e82998c6890d5d4cbe3778792a65b039c015532b82360332994c26905a94c9e1b083a4a64b18642ff87a8a647146c990c66323f94c7e427890ca63b122498dd0b70f114c6607d8150901717a44058229009a03ac0be802a871311141c48786a62f211c409531585464424387852ca6271a3c15153118e0e12041a4807706994c2e22b930aa61f24443c9530d8536047c1a34891901a2242985c5e9259d4c2607b822506460c740c193078cca09f2982c40f0136084a981c44b0bca1b243c45301830a0e9297fc26907454bf63a083a4a5f70a0c1df52f982ca0e9a97bc5b9227d4bd603b802aa5e71b8c07d8322a5e3180485452d588fe4b52977c46f0f224bb684a8236a5d7033c3648322a5d324443c852e78ed23b5a972c16d04390e268788388a5c70ea4970c433063d4b7e427891aa5bb11cc1a652db8bd248fa96cc7690f214b5e0bc8220a5ab048c8d452d382460d32968c6890545226644c891aa59f03dc11547fd900a1ff2847c47107fa423a966c05304ed4b2e23782390f224b260cb875f07b94b1e1488346a58b197c13c50f98bd243e2961c5e904554b063f78814a57f07e48d052bd8cbe452e024827a8df3))) (q (ReplayFast.packedGroup 6 0x427c196818528761e1c3a0949e865b215c84b8859213e52a421f90b3065a1e243c382690d921d04970549f90ae425c980842f0f3a1814a4f432daa4e52a4a698feb065a5502a92c845106a0a0c1f69524a8d309a416b52fb97ce54b463042e982720dbc3c6888713a2378ca4d94a9087e123442c909f0ebe114c174818528761e243c386c90e825084a9392fb1ca950ee2ec9468a5f7215c422930106a64bec6a142e9a95210fc2468859213e215c84b875f05d242ce2e485e5046e2f9a4e8c60d090652146f194a9087e123442c909f0ebe114c1df89d105d31e241748e5493a3176446bc52f026250ea1dfc23f216624048c742e9887e1234aa08c6d01ab0ba4175842504961b2442c909f100a215c42282fd0e3210fc2f290ab043a507c3a0864d02ca0354a1086d72a4e23441e092fb077e019c0a989d10f651ef62f287888d7b1af43de88d70dad550621f848d08a631b4a9fc85910ae4bf41a9884aaa7b11ac11b553ba13e1e22905c133241554e61b190baaa6f179422594c7043954d62dd8212a9c304bca70553384e6061c1d355318ef20f729d4c189275154be16b807105bd54361b08455030a4c041d08669298209ec895804f2a1954b6086846b28e522a6a1181b711520a92a95c8871d0d4c569b89314a9a73d9c9b88fcaa98f43a48554887a986389477387b1110e534ca639522aa3b20cc40448cb8bd6547234cc8dd11961a62a63d4c728a6549c7e85529a8ce30d2a63d4a9087e123442c880524e6531aa93cd4307da3952a92d2fb084a0cc2a91c8871dce3894a6187b129a65486a7f8fd0aa3712fc29454d3887e534ca7e94f10e0a546c2468859213e542ca8fc60906c211540c293010e821e1c2ec951da82208b2a8dc361087e114ca8c848d10b24bf4636551988a611f41b0818526020e8413482750eaa18c43b883db07ba545e03d82a4a9fb1834854537b88be23bc171937b10ad534e23e843f0e0a534c304879d0ef253f2a8ac5a31d79534e23e83610c1a52143bb877127ce5454a85845521ae11549f3852f29a617ac28c81310256175c25884b300561d540ad83a4aa2b11f41b0845321ae10d49a382f329ee51faa85cde31b3e31b42f287ecaa131d541d254f38302062401548878f6210fca618e251dce120438394f32412221ca859509297e123442c8805298e544e38395118c1217aca628528910f0ca438c84cd29fe3fac443861caa1f1d541d3550d8ba208b2a85c7070902521493995092a0b367c21f8e5518da1174a82550985de43bc34994cb28a71ab4a2954ff9caa0fbc5e254f988660d22a79cee729863894a79920929fe54046cf94f92a0f10fc67c8c6d08c25416a339503a1a21232a80c1b7048553fe9048779087e442ca7eccf91da22f14230942d29f74264246547d8d5a51f2a7cc77106c211549808185074219a43aa54f78d4e1cb2a7ac6a728fd53ce1b08481217553c622f8461194d53be9e1823e915301dc87a461b915201dc30d54ed8a9a175aa75c283204d2276026889ca9d317ac28f54e79dc6367ca2f8c6ca9cb10cc216925497732ee40d58b42a9c710cc21683a2a9c304a401554df82fe00aaa6ec23f21920752a6dd4cb086610b402954d99722392c0ce8cc480a70e8c1d2805304f52006400885ea223120488854d786c600aaa61d4c31d0d535619883b50461533e4819097046d530ea6794c2a9a7298c53393caa8ff1ddca3f54cf8d92533aa68c1810055533e21f83e50836216484f94cd8f12178475e54c39dce1ec41f286090e0a14a439684f30836147428c8859019e17ac40294c2a9970d24a5b834ca9931a443c054c79b3e519c63654c5a256175c34887390b0a1e02a61d41f18d9530624087770ee2495686b9255086952fe230845d198952f6027886ea977013c8d654a988be52a2a5cc07723d552de03b82a6a96b434420d54b3a9623d929a3c7050c1211f49a3879ca963348c6e48e3726e242baa57cf53295b04f47b254aba276465c86554a988ba3702a53c1411ea5443e240910ea94b0d9421a54a38942128c28254a1821a08daa4fccf91caa3b44a4ec1ab0461526e6f1810d19f1526631486250f01516ea2d83a8903b235440e488791c6221c29d5497886a435c1798642a913114ca44549584ea0c82a49d3eb226d5246141948f9e023f24a46c0710541522e06582faa9130c7ca43c38f0869521630684830f39520e3a888ed10f942fe2f090be864b0e3c192548191b21872a3fc7710c8551f614880b305b951ee17986c6a8f311748675477879608faa3ac7070d5a1cb2a39c5f7046d51c62308236a8df115c0818322a8db04340cd8230a8d706ac2fb8234a843114c1349421075151a6081822ca8cf17949d1546585de4232a31d28104f60124286466d896219b2a30c4c30a59517e86085e521d24e8aa2ec3f90835516e2198324a8b31d0c3e054578dfa1c04321526186c24982a2ac4550451514e059940ca8a3114c13a930985de0c7a381c4bf0b2d1bfe37f87030c852086a1a93088f8b19543e244e789ce20829f7c67527dd4f1e21f93c69227138448951b5802246d2997c46d265d50962f79424a8071954a0144bb80be12ea9b4c47d26d116ce2fb85b2a5df17e4977530188aa4c02972c44325c94bfe22992fe8ce70af4339526d80fe49b21e2c15d07890d7e126835e8f8f) (q (ReplayFast.packedGroup 6 0x1334009802d0096075425f8fc91f763f4c7ea91750cae21cc87e8266ab9356f409c8409081609cc05a95c92b950cbe7e48f65065e3f72ae5cd1111ce2dc2ae4c1392b7a10242058273016a0ff47808d43215e020c5c84f71808a02d2779c28105464de415093710d1201ec7b8949b1de53dc668e80d51ec2534c1d98f709ed71d541d14ef39de6534c15f8f6aab8f455435895c58d0a1e72ae1d13b232e0c8aae0c4bf2b6d56fe219831cab7b548c22984971d0d56ee02280b6ab731d541d455b78c0614a2adac165074156ce03680b92b63004409b55afa38601bc05a55ada83e123c0a155ab8bee11bc96c81ab259156462359590ab5356a415c82b31f7156a677f82ad1df9569ead382b505663c2aad3cfcf057e3bfa1c9c393086956961f88bc4aaa3182c11f95510481568e229827303120e82ad0d5231d0d567e03781d4a5d7112c975559d808a0c723cac75f0f29566e03a913aa12b0bbc1a390ef020e1ba484a93f0ab330d341a3868f2b2f01c4153559585424dc403d823aa32b0b7c16b80712329564e02383a6ab231bbca509095a12a4d9aa91c4852a45563e374878eab1b17d4997558ba38649fa88ac2ef222951463709450ab1302f4780511588fe4452862c5a32189551e0e583dcaa47548c77243c183360f02a91d5472a45561e0819552aa4704e4034836f2a4601a4ac1cbc50b8e3a8cac18fd6ab0b3a8cac1c5af1d795606301847d0ef25592abad3132ae955fe2fc9136aafb4c4c8849371274955ee08194e8aaf323f42c95577a6f24424150807b0b2d34ae04180851a5555d688493710a5955ce22e83ef091555c60cd8f9aaadf528467d4ba98106021c5d4556d8c1a120c30d546d978e379467d946d1cad55ae1b181570741394e7298e56aad310fc3c355678ef21e72ab2c7050f39558e5e283f91a85558664c94a11aad44563849114aabf10bc1b1955d865a0902a83c6e92a0d556e9098218aab3180c45955578db21b1aaaac75f0dd21e52aa9c269064155460d7832caa9f1b8c190554d85ee1b1aaa4c2e306614e5e9f49396aa4b12fc2835505821a5352a54cde319f254b4768531181b23d4a901d20929961a4c1a44feb84de0e9a7f4c6932909362e0b2821d0432178c06c8d8a8e373fa47f5871b1fcd42ce048851c80d301a47724e539a8a0a0c6f24069aa8e1ec4939806899ef1824382941081ab34440868c8680d301a4200950500d2100420680d505de55243849311090233dc90440d59dce01a430487050a5e480c21f83e5080252a4206848710ae425c083937119f208c406a8fc90776395206ace55087e52a424388571ca6216484f843f2952215c84b90b30f1234445fa8c8701aa5352901c60907ca10042068483048252a408392031ca94c06101823ea4071c14a42875f087e121c42b8d431ca754946f14cf7a3d643ba5f3cbe7193101a603487b097cf33dca2f8be694d7394ca2f8c3480d3551c03442e9897e14b2061c1bd098a165a034c069030a115406182e924060d8498083a1049e19a4384954d14d617ac116804f04f6510c9d081b12415553690487710ea9480e17480692a261eaa034c0c305d210fc03484632a9e0d84901848ca85f511c964d0950469480e23c885710b2425c48888052a0250ec2fc8887a88e4b2411a428d8c161c24aa6406985d20dbc09c8887285e553c1b08479288606ec0df936d0e120a441d682ab0e320ca47ea8fdd1f9201a430e92030519553e0619504a93f0c1c12b83a6a85f030c174843f285e0d84a4f9519100a216424684612a0233f2a4fc43f0e0e4da4a80949f100a2164246846119f1527e21f943b08c2123442b90970c12527c2fb82372a0f041c297549fa93e3182a17d5071a8e3964a8c90d1285d541eaa795071b3d553e383860d2a9b04d4297554b84aa535aaa4c43f18e2351c72c83ed2a9211749095549a83e033c371928ea23f4d9c88f93f0837306e412140c38186551e3c687aa8187030c3d85545a1d2507aaa1d09f100a1794a0f8789019e1b2494755418ba2147a888c7152221030eaa0871905d2550c63883290186118422e8cfd2a023962061c43f0185550e17490bd0e0e120487782ef08a6482434994cb04d21b8c18f52eba13e201422985e525fa507c3c4843325d555062298185115154fe2ec90b48187030c246552985e610d2a6ad097106a535442554a18bf25282a8fd431066554666d1946718e1489ea1e88608d7b06d491340c38bca114c17e88592a7e201484f941f21561e24061864d0d79542e03680b885d30ba43d551a78da20b8c18448a982060892174c2e90f610efea8190b885d31c1417483bf06c24da4a7e88a929e210fc09c848d10b2427ca8f48a9a9e210fc2468859115220148d348a990ae216484b88052a510efe174836126d20efca8c88a8a5f71d0497f48a986c2378ca788453087e123442b8859212e4bf497d43bf88a611f41b09485036e435c3bb877121ea22a413492ff074205fc0c3832d0c561d52174c13906de1e3444382e92a16061422a83bf02721824465550b85d2542aa94d43b25f654b4a4fd4671b2950ee64c946717cd469e6ab946718252746a948d72877f183424194852a1611541df432d8262469a174c13906de1e3444389d12936378c09c843f06de1e3444389d105d20cb4a54848c865b114ca54843f10b2) (ReplayFast.packedGroup 6 0x9c61388ee4a937204c416c7ff03e509c6416845504e211dc86b949b0c1a534cae694d188aa17ac9398863236a5342a4dd49b2bcd53361d28669295344f43aa549b8892378c171827108ee57c477186d12936240ca66549b99f211aca4d90972a0a212c11894a91caa0d4c0cb9530abe33b9413887a10f1a0dbc09c952b2c0e20b422a81392b4f17acb0854d1a9a2515295ac74102ca4e62138c271256a1eaaa91c5f50ed24b642d18545034215caa69c5eb218d4ad6416845529a53c8633492b5074109c613887a69bcf240c3c443b7821a52849778811102a1f4c41c83b7066109c613887aa994f53c421d848d10ae244484b8ca71bce2dc4a1693f126ce376c6e0c10719fb1ba493d4cc5a9e210ec24688571222425c09c8dc105c657c467e8cc50bd64b649a4822b19de1ba430194109b83329c6f38b712afe3702138c27108e2378cad395e705c633e4773810d1e41221e2fc846f110d1fae3f58cf884e3585441681391fa2548c6a196190c0617ac87d90c72822584c2eb87010a8e4b04127827128ad58663bf81d30b823f847cd889f913e3f5ab0bc0112641221e84b8911110d5856939882cac271ca4a084669874219a41d2561199ee08aaaafc60b2abd558603e81d4861b1124186878ba3661e2a6d1cd7d1b42368c21f828921325582b07d0970b6544be2fb85a3225d109e40b8426ac1b0c0c3e955f78746199402955e981063512960c2d705be01c488d47eb821a569caf88d430fd6020c0a14ee9ab4e33ec7748d452942043404192c102855476a8e830caa3f0a041ed534988da20d4a8f4feb830e3faa416cc6d1dca17944168de30fda579a144c46309190a1e1448287269155be03a81ceaa330b8c183549f85aa0b7c344911a9b1701448d6482d9d0e57dc2268d8b1bc6579c22382e32bd220b41a983611dca0b8c53584651095362e3d0844d1bc6534ca8c482d81b2111c1338803105a362ca4f5519abee099cad395e7088e0b8caf4835306c25464171844710961f4c401881128ce55baaf4c0d9088e099c1d183a504ae57a46c555199dd2546467e95f11005582e85b848cac13465c00791acac0f120c306823f2c0b18343829485120214a2b01c1072c031824affc7050a5d57f685b90aaaa8f0d84aa355fb81063442afcc60b0a5d57deaf3874118da531c77255f588ca11b472c55f38c1642a2af8d0972a0a528472c55ef8d261df2af6c491123557ae14083309e4350bca5082811e41531ea639466abd3547418355e784ce367aaf2c47521b9578e5358d72a05b0aec8164be797ce33eaaebc0d92b59569e235846d19f93c8641d83309e3b368406c8c6e9e233c7478882bb1e41555e6a28d0917ea321c22482e32bae519aa69c475092d1bee37d95569fcf569c7f394d3056e3c0aaf0c0d917e9274672b89d11cb23314401846d212e5282aebd4d510053f2ead38f031f960adc7f3552f81d654bc01555c58d0657123fec7fd03ed52ce2f195d6a96338dc6918dc9296252cc857810d0542333caefc1b5202d576e2f1843d2baf05bc10e55b584ae56d2aeac713054e0d1aae7c0691d0d558eab18e86ab933c04ae7808316e155c6229838f2ae156960b79398ab43114c139959caa47569472a542f8bf211bc1b083db2b7a3bce3af8197285d099ea9182671de611cc743548d81d603329eec70906953bcea9182671de611dc74352f5865a405a964c44b21713bcea918e8704ce124c3d3826708e24bd488484750862114c09c8ef304d20c7c395872705be4b242964ef384ce11c497a8475291a3bca97ac2670862114c3d392f504d20c7c39582d6a5eb1e9c133847508e2116c2188ee508a64bd46e08d1d198a396408694a11022205440287ef2b424f740c282251fa23f2406782b302854f7668e843108a62e4404193dd0285568661a93dd283d550e36d941b8d8e190a9eec0cf28354bd66a190af1bc54b2603694aaa25f151489748e788de17e4964936684cf099cad0429f8272021ca958e6684cf0a7caea95d704a2099c17784532b92577c319868f2a724bd418e839904490a7eaed95d50812102caeb826705de3b9409c95df0d261a3c14f919127ba041c9048d4311ce2d0caa18bc8abbf099caea83fd0812575c17794cb2bb2577638487a6abb7442c13353dd88a63dc49ee554388de4fc4408954318d9576638a92090d26532aaebc26721de1c2413390ef0e2a1e9a84ac46f2129550e2259542a7bb4f7405a55d5a45a099aadec36107b1099ea9195bd04ce3a1c7b0c40b08120ff4150937100f6565472a8bc5293633e40cd8f60aba71cd41d44267aa46099c74355cb8106572c037806d0475572e1418f1aaae30c4c21a4267ab7a0ff4204840b04ce572c06ad5d301aa37045b89571194d0356aec806d1eca035408690af1989574e03780752ba9572e22983fd0812102c09c95d72b96574c18e913b295d574e09c91971ee2574c6888dc116e2329c041819b1df1572e205840907fa575c09c8273016a572caecd5cf169e3474ab88c86abaf04e48e181cf016a008409b95d5ab96574eae780d51ec9099e13395d18c165732ae7d0af11ce2e42ae6c23f00ea0902ae4c453031203f41124873816a3dc4023822484cf462cae495bd08120ff4205826710e545d6481891125b121ce7e48f011f760abc6a1426785fa0dbc09c80bd016a)))) (q (q (ReplayFast.packedGroup 6 0xdc418341b7836e47da8c4c4690ed2462496c55d582ce05d43e155cf90a6243c3c255cb8cbe09f2ae4d09701a956b684b8911110e10cc88f433985de439c48a8811223d0cd619c84230669562e32d86b10c621d5aac4c65f0641561638e8788ab071b2428e50b9900a427c85c8381215555e634494b6aa57110c2f18179043954862f2817926a5543642c94c388ba122a873c44b0bca201484f90e6a23f11bc88f546b88ce51aa873d41f21ce1e22a1ed37926261e72a17c80504394a1602b9284a7e3196c3ab51a18026006c05a4e8b809e01341d04e538ed23b42514c13f1e01289e21d830893a31ab416f4873804a005c08247eb8bf211bc11a42f788de50f206ac46f27e101a606a910b00d10a7e22a93dc84cf329c02483a080d33b9403495210f6101a6a908873027201a420083ff04ce1e34a6189d080d3548406a887308f20d841b7813900d2099c3c687072a560a7c148944307b60d247448e530ef210b417b81d1234200a4334947e853f04e405e95630fd5099ea9087aa80d3548406a887308f20d840348a29144e333c745870704ce0a44a2183db069206c43b88777085a0bdc1cc8643030e19a2133c06906de3a2c3c680d50e0e28a41338d7d1a46543414f8c4301b256b408386092a093a2e03480d508f20d841338e8b2af2310c22a93dd052250baabcc0691d16099c6be80d508f20d84a338887100554868478872a7bb0614790936493a32744ac4487390e654849ee87ab0f1a530cac154e7ab0a2f129eec8732b9d368e86894409a3b4344144487381aa54844398d1d2a221e9a68ec2672a42539c439c4090816113406a82670272367cabc8d1d1e02368c439807100da4f726d1cd1d1e0204e461a8da3262155e6205840919f2350c5e281390336020c7cd958b1e015486ae495792a4153fea7f8e86aa43548474347eb8fd63c0a8a3d1c3228d5726abc95ceaa231c54a88559589164264abf557981aa555e226917aaa0b1c2429754b1920642aaa47c607097e51b609a852aa877183409a93e38e2a14ba9d4c2f501da033297cc74125f14dbe32f865b074d4c5e25f92a8a5db4a0428e52a98c0655e287ec1a1033633ba7b0c6e9020e0d2a78ed36f06953c6e31b862f0f010c36368830c9dff1a4c3c04ee991721e4a5a7c797169d3a2612982510691394e14d934b00ea0d2a1ccd20b0731355e2a481ce9a8346cc3c24d2b8c0a1e72684d317077933169b3846f0bf24bb2653c3a10cd209ea5f3d54d0c852d3e19e83da94d71c343898642919309c48d6469d8cb21ac41dcc62f0dcd0e76488839d076f1ba49b3439d88ce425c48893f1058e041c42582e10699071e0e381c100550996132807b068d0e661a593bd053600aa163c4690bf2511c1dc823484e3013402783a684cb57541a640d584ce09c409c80d507fa0ffc20083610f561e3423e89d11e0202f4a6182651bca115421a8873003201c403682fb0e160cba132c1391b463c747a940d58d3a1ec413883b717ce115406a822503120e641ce869d1dd21e341b78a6b1ea63f7c7dd82ab0caa00e46f1826521fa23243828fdd058e1a6e0a08f00858f0aac38c8139058e0b4c7e48b4f1fb219e4036869b099a02da5f3c2670d3a0edcb018ee901aa1e341388f531eca3c74a61960702721824382852900f2050409b8f01002202da34ec0d521f60edc23b826704e2102466280d51ea6102c78e8f612bc62f9c45f81070d3a42bcaf08ca697cf3d4c78e95e317ce119c7a98de3027a42bcaab4cc58f420eda5d4cf0b1dfe0ac477e469d9bca355c609869d2bad035606a87b104e20edc06a8ba90c1a120c11f8ee50f1a530cb024ba9827233da5a7c705065d29ae09c89d11e02523c05e94c31ca5274674494c30fd72ea46958b4e81ab0edc23b82710812102c226826721ae1fac43185eb01da08a40c08391086a0bec31c862f00560a8caae80d48fd70edc23b87a104e2102420582670272368c7808d091d121a746628a6b1ec2517c8578d408d3b57ec5b843b7876e11343d543b7876e1eaa256c0cb25510ede1db826704e2102c20487eb08ea27442e895cd054212b40408f1a895b0edc3f5826704e2102c20489d10ba23d4c23a823f02723c043d380bd24fe1c64266804900963eec7e98657095a1a7429d49d19ea608ac4e88d0901b23316598808317e9274623a81391e02462c9f1927e8fd7099c3f58d9f01b243ec63643b7819e0edc4e887ab0ba258541388139081211d466295cd05423c6eae48d4293a327443d54e89abd22f1a6d1cf71008a006408249d1819e0edc4e894550312060423a90d72ab934265ae80831a1134765c880831a3927461338271019e0edcb0a840913a133168c5806f1ee1329e23a8d731a12565485749d19e36367a1dbc26704e20f943f58ee9076e53c420d8da310ae216421d8ca7198a425c40282e313a251b4a82943a876f37246be8e891c6e3a2c66795f505c611241db4ee984e201a420694b08fd7099c138840b0812378c6cf8bc505c63ba422487eaa72f4e5caf84f5d8bd611549d448d7a90a183446b4f1b88ea04e46f18c6d178a39546a1959501b2020c14195cb1eba3dc478d561b820e56b2b0cc7350d721d52b0ac2710816573ab09c5490bad58461d981f0aabb182c863955cabe310ec24655e785020f62138d5f104e21ec2a98c16503e1) (q (ReplayFast.packedGroup 6 0x3a023e2d02b20be3ca48248f8d202a0abc3e25477a9ee521434884830ee251dcb6a54f78dbe53dab6ac3610eaa2324b6e86d927965b54013801504a2508c0c656dd8e5a147435680908ce33f847e48fdf1fb23e6c1dd8670adb7132c318854cadb3190c7449176adaf05fc0c3920aada30d8cb6856d58c861d5412783a68b0b161490356d38b5a16c474d56d182fe058a34cc07500ee56f2323cfdf1fba3f6430e86470cde1a62a7ac70508fa3a24304879d27ce1cb4aa694f4ad9f0ab47dd56cda26a12342f78859100a427c3c48eb71b36319ca1f8b10ad9704344f654c98f3a5294a6454d7a1ae535c21a56c9842a08342c085bea8d31034a3456c7a16e106ab62d40f2d8712fcb60d3cd1611503e307926aa3933a2c13891c90cc2503ab5fc6310c4a1d52b5ec24f1ed709547b546278c121c1429786272d771b8cabd560b887e582cab456b9968e16b46744dbd9b7a4f5ab5bccf30b3e33a26ded69d08d6119c6de462788aa189cb4ac0f928253dae31f862d1ed5569e127863f0c5a56e23ecc40d042a0b748e2820c8c93017426684f709e2022c7ec8fd30fb20adc32446278c4e1204b4a967d24e63d742f58cf72161361e6c385b116c5189e31384550e0a182486b879d2b4e1154093812102364f9cb5a94f328aa08942e980f12d4a14a401589012471569e313969508aa544cad356b588aa18dca4594a4ad6739dc2d58e6aad630fb466356af97425ab62d68e76ad5717cc23096a9a7d608dab53c46b27ad327622f88ef2be23272b52d5c1299214a2b50c59f1ced189e3139600a81f196c396462788aa11f41b0843501961c14304879d2d423d743bb877121ae5604b4a86270302232ca0790bd2a525a9407b8150ad4b183c2e091770dc21cb4353969b1fad232e382860900da4f9c015462788aa11f41b0843501961c14304879d0ee2435cb4b8627079642f446587050c1203dc09093e72d4708b401585d302c55a861b08455030a1004b4b540f9eba1c14304847d0f3a1dc422a90d706c210d43138181281e4f9c1cc540f8e0a182423e879d0ee211541b0843521ae3d74313818101960bec31c940f00555a6e7c3969a8c4f0d8422a969707960ffcb4f862b0c4e522c1cc81630ba65152b4fc27b2b712d367cf8ff1200245247fb84d116995a762f9846122255a6e5de85a517595a660f48f2903ce3e32b4bc3a50e6a542633495089f0f169c2d68eb483d340ec79281e91f0d5a5622a84832cbd5a4ea9591e528d54ece09293b2ad2304949da43bd88d60ef2b47c0ad029d5a3623d9428ad17049445f568988d650b2b26d57d1f91509e05f8f7884f34a0413c91bd0a3946768aa868323391ef62258805213e507c3de80cf2c9921163058475284d0ef684b8845109608c419583bcad0f438c3c4568586aa598a966d1bd259a0892a6cc43507860d1a5dccbb929b10f0623383c0ab631b24abd5127a24e0f3a8bbd65322ee190aab7c06d2b6202da87ed67d2add2ee687e8bb8ad0703f40c182248cf7133433d415d87a20572b40c1ff047d46868d0959eacff012405a567d8042006c09b5177a2ee009409b567b85ae0b5405986ae82bb0574b3cc73b06d94b5e22185e325ad59b62f581832cd912b60d884acacef22e496c567583564622af1c1bd00da084aa77c60729dd0dceaf18373044122a622b88a88673113c2398338ace70fcc743567180f64462b1ac4752315528623694a0ab9f05b4b1a55ad88f256b217fc44105fe0dfc1b895ceacdf09647dd566d81fe089ab35c1cb04851e3e33c867d0f1d59a621c848caccf10fc3c456658a8e175aaefc32d2bbe00aa8adc69122b5211e3b9859a8783204c42383c0acc70b8c22087d2a8df1b8ca3743c186aa0fac1e0442786aa109a779c479052211bc2fc94431de60f6a3c2d09f0f0a598641787d306f20c22b12d0f30d825892a8fc811102a1f4c41c83532a3e0cc2b2fc60b21ae17ac43190c92ab959761fa94b525c959261359648acb70f9c9f55659a1722042b2bc15f0bad59563829484aca7008c00e8136abcf10941a995e7066159463cb947b28fd593e3fb81acac9b1b24190564bac663af2b24c1010639591e39e854906d9587e743961f1ca956562379594ac8b0da41ed5643852211e484a438786aa0e1ab20c5d10a5d58fe148847921dd3ba62318ee8ac7b152c39f562bac561e4ab1dc5e52c5d394e7298e54ac730dac21a511fa12e244488f4be7849e00ac21a836b14d62f9a1c4c74b0bc205cc1c4533d88e24cf2b1bc8052a5558d60b98c56ac6754ac87484aeac634344a95562b889658aab17c3f524264b92b16c26b014e0b7ab15c915123a218685c8860ac53093c12882d6ac4f09ac0808320ac4b189438b50df88ea437ab11c1a1231158861b383dcac3f0f9c712561d88ba118c72c56158ef248221a8d097122203549b3810706a157ee181884a86a31ba41a855f582da3de2ab3c47d2acd20a62a2855886e70df41b98829060d578e22095e2a9f30ddc1834b4f85224b1c1a58433169d4e2e23c8291080653e440b891b288e4d9c3af86e9271553e6201846f0bf2035411a8107032e57d4963509d91de427442c85c92a754e3e1198197271e510c3cb94f8abeb10cca2155e98e124e82416c82d100d42e622590b8895b0d9ca21433f867e12b2af1c8031012212c41995e1884a) (ReplayFast.packedGroup 6 0x1048108627024a041c9f387a10e32183c0a893950146171c39a872d24ce1b6436f932109ca58a4323969b098e190c3b786708c8f4004323866f2009139630785c707ca0b342728675ad663c5cb5c4649805e1824382852f024214a4020864926a24084313867d0236049408393e70f421c6439c814501161cac37186df0b32146c2e9886b01423c5433a486b8c1e171c79880bb0092452239cc02f0c121c1429781210a52010432493512042189c33e811b024a041c9f387a10c1e054407a80fb10de1cb428b900b10d6481c3ce842f085240342a48739241e00aa437c60f0e561a1c04886b5115621bc28c862d0ba600ac6de85c71e62105cad48fd09b7b0d8c819928c990b151c3b785948e7336f482e902b1e5213bc642408ba1661cb2020c02f0c121c14297811b024214a49a893e70c1e010405886ad02a21cb407a85150a1a474c20682dd2c524424819802b03620832020c6090e0a14bc0178529097e49b4313867d0242049408393510f424acc0578739008216142ce84f70115161610a821302fe0762020c7390e0a00bca7b81390c1214a429784bf24da4acc057815101f603d413d811b02424f9c1b780410e56145c28a85850a1a481c3ce8209085e10a4ad3969f0a9600aa020c4cd0e5a13dc04880408e731c1401794f702721824294852f099a12fc93692b3015e054407d80f504f60dbc23e879d220e100439c95bd074e07f490385170a260102959c60f23a6491e17c8fd68cfb17742ef85db18b9022e6de8fcb011619f46414f1580e6093c13d8f15005618941b1928d0995483e51d85ab148d40d6058814ea0670134a6f50218c924422489c431085210bc39686c70d461aa445585490a8e190c00a95a712265af280ec25105a9403e304931524b211f43ce500d89965b6c31886250026056cb4f500b8c9216127abc45325c521ae2bd85be8b0b481c348858510d53cc620b858f1fca36f40454c85856e321278fc42f08520ea278bcc092d553c5602394df01753c4e21e843f18ed022e66996b11911017623e87712c8901067ed8fd71f923f4c7808fbb1f0e193c020805d01160abc95947398e0a18243cc87392d4a153420081b12b79302621e843b087e3022788c073009202e2017c7050c1200bc2974a2994523d925f3c5f3061e08d2563d47f0f39244e206818c91930124a854395872a521a44fc361248d1f16a4c91068cfb5a7420d885f111e33cc2f78612857f19f415f87c505620af478842bf8cfa0afc15a8f108f8b3c4c15b900a8cfb19f43e282ad05723c423e2d033055e3cc233ed01d201e0acc78b4679830e05fc196461b8c3619e415882bd1e3d19e678a82b72019186e8108f47055e40d22c7cb510b6234ba272cfc31eae3fc430d900085f33e1c5de859f176500be304870527ce14a403c858f005e114c93386e322761a1cae18323063e1204a28812d02022f9a017c58f0e0a1824294807927ce1c6401782ab09ca192417c872d0db21b7c33c912b19ee04dc884801123fa19c67f08fc91fa63d4c7ec867d1225191e8008ff112263d5a17cc7050c1214a403c93e70e561aa417c8679225633dc09b80110e690be638286fb2a9a0be409b44e5805e163c38286090a5201e43c68719099a570426094f70d5a1cb436c84e522561e7467b967d22ee11f40ec91090c8e144489e86708c8f44243e282dd016613e47f08f9b113e3f42272c6090a521304ae093e70f1a1e6490796d90c7e1ce43b8915b2812145c2728329099a191a3e2c60f081a1704563850c8c3740149f98fcc89cb1334155948b282e532430d82d705ba0e7c27c84e48c370e5433a402f8c4e163c38286090a5201e49f38719005e186c39686d90dbe19248818679225633dc09b96170f8919e603c87990d225b643b784ca8c931c14304958108fa132c3bb879c8c371c14304852900f21cac45586870d6a0244ac0865f0cb61474b0491ad0902532c0268433085a0ea2017c7a10c4e163c38286090a5201e438c95c1098253dc30d872b0db21924895879d19ee59f4152847d0f8a07647e48fdd1ea63f647cd84f52502019c780802f1f7519263048529098201e49f38799241e5b6431f83650e721dc48ad9409296e145c3e294cb29b610b420b81db2dae0ea4a31827b243a00b47e48fdd1ea63c0433c81410c911f1609b801104f619d230dc7050c1214a426095c12dba58248d68481241253d4a65804f009a1e04219842d2ba5163e38286090a52120ca42861b0b1e08fa39ac72b0d5247f428e461b8e0a182429494850d22120c03c93e70f42132ca7b861b08a6499c37190d70d5a5b74b2881010f02532419683650e6a0c4497083a902fe105a30dc7050c1214a403c94850d22132ca7b813509064f9c31387a10c1e51dc30d8f1b0f02522c31f87390e6a53248ad84370bb21f1439594090a2e2324a5385c1243a4c0416e54a78556133428680b30156466c272cfd71fa63f647bc940f1f0e1392563c2cd0ce9232636484370d221e0439a80790996183c464859d0b8248749808fcb158e2b26a538f00958f2b24563845f2d9923262869463047e501c8d081ff074d19d67e48fd322923d4c7ec867512251f1626681070e5a5b7435684f701221be406791ad009a2324016804f07ca1f14a078f8d0836216442e88050fde087c0a18fc91f760abc5fb4f8dad42))) (q (ReplayFast.packedGroup 6 0x31f4564859d0a162b2a333cb950bd64a041d18667295140365648acc9f9b142425084b10c8519167e6808b067e1bf438085250e121ca439387191e2e1134205849307fa102493194a522ee1914b048ac90a3a4a0480646458c1e2e5494084b10b8e19127e6c1310256022c19f85250e521c9c38c860f1e2e1134205849307fa1024a529263294e466c2e38fcd0c8b1f64322519b8a12128425984b12336552cb4f54a78bd62e549dd928127e645244e95497a92e373cb538cdc956317742ef8ab0a92f17742ef8c50a8ef1774588cac316222bdcad58b20a7df180c9f353d9889636023ecd69b0b1e1f648a44f3188161eaa1c8c275072119e67808fd9056e3f221c8c4530256093c139838f07364f0c19695290efe3cc215fd18f2775022e1c88453057e3c5c04593ef026619e2045d2670dc6182c095813108ea08fc9f3852921224f64080808a8cf3499c37180112b8619e403c918ea8c7129431e86330efa164236cc60f08161b629f7c3911e2e423c15f860f27de48b423990ef0816102488185c70fb24aca9f9d4f304514fbe1c8913b1e2e423c22995c32956465c395937115920c745668fcb092655c29ecc8ab0d0e4f0c31686b4a6a34bf4457531580a247f2907c43d043d41ce907907309a641e2971c253063d4b862688f3ca41f1374274906ca35b10fc1444fcda54e2e54a5d851c9e134a9c28e464586de3c248008fcd09de0e5415b86448e6b1154a79954b2d450c3e2a4830e87230e4415f802f0c1e1eac39a91ac98fb1a842f88613115a22bc84b8805200a035410e844718f946b633e840b089a041c86e91ad08b611d4564920f27ae2b02907d6c52b6e503a8e4c51f0116463a802cbfb01aa2f5a565d3cd15952d3623793d68e6b102c85a81852d92463a30dc61b159a14d432240538eaa014a1c8c391057e00bc3078b4d0f5611348479091085e11d423980112cfa40148d6818d0e6a542416e863100ee446a802c01121f617ac8cb867900ee0b725a6c391005e183c5a687ab089a125c217847508e60044b3e9004969b0e4430782bf0b8e00bc22a8f5d0bd619e4115872d27ea14543d5908f092e11d4239941121fa4dc430185232d362d328d6d1c92359355e32d865f07451f663018077297255f42c88597026a355a1c8d2e10c060e4429444e7a79a1f64580439187220afc30785c71fae5b1456491ad00a201347bc8f0109ce3f4a1c8d2e10c0614a478b84930722031c97080790c064f9c30782bf0b8e3f5c90794f324e14b8615f92b3ad364a3630786d98b8e3f5a33cc72b223a146215fc02f0c1e0afc35686d904d219e293cc5dd0bb639e2936c7691d01495e62f85ad166d452e8a58b990b4e39c28a5c5ad0b3e2e6a896c4632c15441e8838bb50b4e3ada883c5ad0b3e2efa322d0011e12400c7e68fc30c8a4fbc019927890ab215442f46d9857e1ab439681070c1e1b648c785090a16167478b844d0812145429495c10bda182c2e090b50cfa4374564842f08b62abc30993d7115e4bf456146d9857e1ab439684a309823c5c226840910de0b7436c93cb2042529419d948aa04311c423991088cf30b7c20487aa857f0afc9338f17057e114c33c918f0e564854810849308e6570c03a95c10a3213f41099246a043183c86e902086c719f41b18b1ea167184c45688af212e201406a821b17d13286229813108ea45fca6b46a19a2a5a9c64643638be244b4977846d08d2328215fc679005e183c85983630a12142c940859d0cfa1eac22686a1211e57042e0840b21ba10bc23995f726e20afa350c72d06c71a8485991ad0cf2463c395851e83b3329c106836303b142ce33c918f0c1e42d4810d5c1203b1704923500f9dbe167c765500da2922b32350c6790d42342e25985088d43183c0178679002a005c39586a10d4e342caa6864306ca1eac226900d09fa015402b83a907421cdc883840b237e491a806c60f005e19e468587ab08e6141c86e8d0dab821702685d21500210afe3a082bf159a34342f88613115e427c5fb93ad2156342a686cbfb1aa2531c686500b805e1eaa6dec5f1225919e66de85231e2e113420586790e56497c86e847508e6504456491031f962b3233cc44d08165af425f807909461cb427b840b089a085492f86790b0940160c68ca69e6358f43214f17805e3c5630787aa8c9f193c9ec4dbd8c1e474c5fc4d8788aa552c1d283a3049e53ca5fcc4bf248d2e562f585188723115403c84a3044a0e4421a90d7019653ca56fc5f327ae184c2378467115a3944b078b9485530aa42c84adb832e2f9a46bc21f283e111c6c3486f849e4072435c70511ad1f662d88a968e7303d401546758bba177c5fc46718cca452a187c363251908ce2f9830f046519be230848c8c932b6ca358ade8c8f3f5c7ec8f011f920adc2c7462780ee403a008c011001e04da272d257152d01062299496805f189c3d087050c12183c01793e70a5e4d442948107024a048408d80412042192427280f501f6051433785c70c8e1cb416c8517049e3f5c903802b0a925a6a323c72b0d5222ac8fe85190ba6191a337c40d0fb20b5412790328c8f033c33e860f0c8e0b54127802b1b7a171c7eb96b32d7230242f98461046e2044402821f189e16c42d58b2c8c8f183c1f2840d0b8e19d47eb44e5805e192415586090e0a14bc09093510a52) (q (ReplayFast.packedGroup 6 0x552c1d444e5a3a614242e344b5896a39942d68b96896b16c42d58b9886cb10f427240538c1e402c045815101f6014a0ecc5f11a05014e27983650e520764204808b029e046c0908151019e2114029802f01ea12d4ae082f8896b1674b4d86030b0a4f9c316865d0056152425a44f3811607641fe814f02a20d943948107019e2114029802f1fae13ccae0860f0b8d13ce27992e1115e2b7c4028c9b20522fa21b2c1d908120ff4045814f024e4dc40838151092621142268053005e0d94396852524a6521c8a4867517f10d969fa91490cea1a8428a83648a1b04940a741d983b2022c07d8f3086cb1674286858e83b30d9439481d905ba2c44017860f0f56423c93141d986ca1c2439486e900a6022c017891302a2053c0678107024a14944608fcb01f2076463f867517f6184c650859d0f26142c48a891b100a205c46b90049943118c2368d0e97f7349c6a88d1517f6507c86888ee8c8b17c4322861292270d94384872900a6022c0178845029e423c083852511823f9c4898bf98d421674285858e92274d5c33a47d988c6117c22e8dc486cb3c5c045844d16220d9439587d90a46054424b842f20420b74afb86610a2e52a23ecc3650e56022c5888127020e211468680530a16054428a93570a52180cb4d87d9292d0d966868053248e2fe404593570e5a491c3438b110a46128c08d8121108a11346868053005e132c1b280cf01ea125caa58d570d6a244c8fe84b58cfa3f5cb5c8ca12896200c46b8c4f09da137c78243658e5a472428e886f0d5212d41b292a70741491e68680530a52180c92352a587464a941d052e18bba177c61c8c7b18ce56ac5f5522988921e1a889c5dd0bbe264a686c0530c1e3432350c1d90d42322423791129a1b34342e35029888e087a798c151011531fe45688af116e244440287d118fe4d9c6a8941f17f53c9e402920e9e4357b484241d98be217cc646405383b21ca4017860f1622014c20682dd24c6233c3d54e8b874a320e21483dc80a700bc3078f3103b2022c393802f0c1e014c3d580fb2505014e588808b02360484017860f0f56113486e8151085e3a2c790817f2d7a00ac31e862b00a52c4e22393d89623053c0454aa5887e54ea0ecc02f0c1e07643d5464984a248a2323ce3d0ed23a822c2c60327b61ad2272d213043d0c3e0bf830e83b3022c226840b108a0544847814f018e04840ec82150b0a5af49f7903283b3113404581510816125c2178e8b029e048421880c7211e21149b0860f25e65af4272911b03b2180c2dd93e70a5240ccb6441d98b7e191c395851505ba14240ec84a32065191e39684fd09ee463c28c44f386c619f430942b39e4e40a4159903889cb5af43188633206654221b1c5f10be617bc67a408b86c61394045860f23a648642e04363805e183c3d5836309e61c24394808b081642d4847921b2212320a1b1c4f30e021c2439486e909ca16741b1808b005e183c32486030a561eac33e84c90816423c88d8fcb05ba2b3464485f30c2622b448893670c8e1a82324c02f0c1e1eac27987090e4e13942ce8363005e1134205908f25c24a345898aa51622177c2258ac10c2622b44579097100a424c97e8649283e2b5c1a9846b2c194b860458a28a5670434b53528d8be217cc5624b13a8ee2a94588844b0f1224344478613286617c4589515188c250b2849c805283e033c229832308664bf2555d2fd283e10cc8494aa595562acc55295ab153913ce27984e50116183c8e9852c99073f2c16e8c8289e700bc3078f3109e5322e230915089e700bc30787ab09e6322c16e808b089a125c810852c991700bc30787ab09e6022caab852d25363f2c641ca29159931fe63f8c8b11de320a839c8b30a591b66086953c8c8f043468a44f389ca022c307919b09ee49ec2df44e5811613943948a2909e63f5a272c4e520e61b62279d6c12d8a142a272c08b09ca4a348cd84f30e123c5c1fe840908164c4c32344e5805e183c798808b09c94a36285919b8e5214b2859c6030b2541ce1098363011614b403e8f1724f6423c2c24f338baa14c2653c019001e0412650cbd30b623ab263ed27b09950d96219836528351b66045852d09cb3f5c51484e7097e1392279c08b0a5a13cc3958f1708160ff4204910317f2191a279c4f301163c5c205852f0c065a6c36c44f38e5a13cc045852f1597174428c489d8c860bccaa147d9a0e63ccc9708f468e6f111c10e4645a61e22b230dc42f08520e8a293d313275e0a921b1c60b011600bc307824108ea1eaa045c64508a6022c29386fd0e02149438487290e4e041c01787191e2e55ec33e8363281a23047e58497250610bc2188475019e0c7cb3e95c304ea01d48bb861b041a084c0b2859d0d4217c4859461b88a622741d29697299a1cdc289859b0a124aca1c8c15b03190d8eabd84530a4e1494083860f0816124c1fe840924c60e44b3e801121fa06341b185c7251a1f642738275159245dc18894a486c7114c333860f0a163f342ce85c10a8e166c3af961906c63d5c564831107290e4620483fd08160dbc3078131047e2b2c2e38c7d072245242c7861a98fb00a4a3181d4959704ac28585090b82128425981c31941199e12792e28c8b191404585270a4a1c243948727020e00bc78b844d211e125c931842f08ea0b747e58011194e0594333867d2c12) (ReplayFast.packedGroup 6 0x141a4b7ca5b14ce0d14251859d0a52570490a852d0c1217b4083911312e640a44e4896e92e720144578932927f516c2964517947e145ca31947c924f12849dd851c8a2f0d142518517057d190611989888a2f24fc4938a3f1fee167452d8a67293a0d14319801f29a6145c54289930c82177c63e89c5020e2d3228bc9270d92296c53385dd12e624344478a3f1fee167428b90c70bda184ab1ec1450a59534e1a284a3094249924b9c78927da11244b9493f924e0d142518017094200940829264924f534c2f684a1172a1b24aa18a3f1fee167452d8a670a6a249c49f84490bba588e3e48788ac33114492f54a3815e05424e4c61327ae22b42379097139225aa9f3c72b2945296e1a293e6939327242d98a5e943b287453f876914b5585e2f0854502e6345281ed027056240f2b07c12324755836202922cabef10bc86e434589420d145ca954ca953048ca5455edad0e4d9aaeac0cf02990d163938344aae31184af853bb8c7218ac3735161881e24821a2c34514e755c4aa6499188be1232282c0fb22090d1653886330c721c5c539862b094614142fe93bb0a560d141a186e722c2262484a84a48a0b141429c8a668a0b18cc31c87170a0a1ba449e8a730b3a128c2508127243614ac28d85fd01f2299c53f89bf132211bc2ef8644aba711bc3224997815e053a4c4c98912dd129654284a5132d51b625184a12ba5458625085eb0206146a539c4a30c1651b2282c50523261e9a4bec6390c56128443986e70a39248622884968a0b464c53386330c56128c250897d0a0e141435880b122c21824a698921094a29ca4becff70c12534c4be55d38a0e18cc31584a30942141405986b0ab53118421e848cab4f048c45f5583887e44d2abdd15121324f4a4dac5a7226926b621e882c933f26d44d6899f0b3e151468a51618c12128c00f802522c214a24c4c4a51389248649089888ffb52cc0b787fcaae31824a695133a266122aaa6c991094a29e2aa2c46b2009527625186092939550e25085eb01f2146a116c5eb01f208b2a6fc44d29bd4ec624193b0a6fb17ac9be553b89a63c2a867c445219e12baa7bd0b7095d53d60578214a9df434410e54df86c20ff41d254db887e55caa66c36107fa11c41ec54c988da1912958c3a904120e8a7e1d0071fca0dfc7e15167915e418684f84ae948317c49a142d185a209f24beca41094a25f2829d06120a5412623a92b091cb11cc8b347e991ca1fa408a4ff79fee137c25184a11fee13547f74ff7894241247fb54b98ba208a2a55c61b21212d3e23e8b4e9fef128c7fb5049899e41227f8c4d11fe1248629c8641124129ce5398539127d52a623f8240a777179c9dd53e78bfa4f9aa53c5fd0bad129625284a3294e133c7ea54a789423f4aa3ec4a3094251f47f784d71fe551f626784e11ff1518e319862b0d5d4f5636493c9a94e4b22999c36108a64cca840c5f72101491e125824d0fa5295625184a127a9257e0b292c8894b129451f46418946182c32048cb900e22342ac4641824a14aa252c641115e232c252859d0bca128c53386130bda17cc2f889bf14fe48542958705024a29c429c893c926724cc30944a5919612924a2c463091512962528a669197179ca3e464189421902252c4a1094a257c4578641900a427ca0f924727d9129625084a30a0e17b42f985f1126612944a28641094600a400b8025119614aa4a2d3c90946518c0e589c8894b17b425189330be2128428285070c6618ac52a84a501621ac2252c4a50946164431e89450ef2461cae04a558a7229c2499c5f10bde17cc2f684a3136a297c294852b0e0a049452a85391265257e4af8a4b269a296a4afc5e50c26128425185070c5618f4a3e85d127921d5452584a10b5a257c0fc854ea94f43a49f6549d8e0a14a2a4bc741290f0594a9b547d89424eec28d86c9019e51deaa293eca8b748548bb5061a0c215b47d74fff88921b442ee87889f4f516c80084d71fed3df667985a119d115962b28f9d0ad23ffa2b2c5670aca3e9a2a7c5511efa153c7c245518aa615447fa545b89d613547fc54599fb20aec7e8520d8896433c9f6408f8c1e1e9a032c065241900c602f803103ce023a469d5d50c451b5646994590da900fe268803ea2b7128c8ad544b88a20892a18c6830d1e0b62a0dc71d0d760c1436b4fb997520af415b8fb8a7ef011c9fb482d82de20b4a59540388be123420f8336958f11e456353ef90b2217c9edc805213e223c9ecc18f21554f160b792c922024d329d3c60108ea08fa900c06f008e48029cdc0f90a394e0e03680b6a6db540c842534d8b3e50ca987c4630bea4e0c8d64bab97622f0c2d58baaa5c711d4a77514388721b448a152e18336119c5f352cb88a609a4a2d432588a610cc1925247819e560a8e4d2c923ca08d2802d2e523ca50b27f5c3552c453f9e86e8f3188ee1e9a694c44f24bd349e21f86d1263657c268ac4af0e964d32687c44304393436237823898fb31f42964ca188da36f263fc8f30ed92fee3e8841a80a7014c78b41b7880a06da5fcc40728f92c4e21e8b12972f119ca4e44ad880e12b2588c40d1fd52b7e01e94029227110c9e2470d8e1a553246bc5f92595219623494308d43180c9cd46758bf24e9a193c075064d163e03a8d288b0b1264432408b80fa4db2029c05326ae022a279c45529e6))))) (q (q (q (ReplayFast.packedGroup 6 0xc1428e81411dfa1d6c0c684ff2dd2490c7ba5003819e0054013851d02823c343ad818d09fe5ba47c181eb200549fe09c8015003a02dc93f830502823c3293fc24f24fd5bae7ed96cf860a3eea3adc015004e17ac858469b81ae18ec316869b0dce04e400a801d016a02dc1f286ad2c51035eb7383e50b0a1d6c06783e503b6035c12783ad07f649dc93fc1411df949de12882550bd61f9c11581f91e1f10a41ec475b819e4d94316863f0eb6094412a85eb0fce08ac214814107b207e478745859396161293ac47108a2435a2c2c139075a3f44033c2511f92093c7dd825122920aac00a801d055e3c0493f83ab017202d493b92751f363f5c26682051faa3f4c03385671ef2195c2c249cb84a2093cb678fc892e3272c06c8970add3251c06c894aadcf263406c89e4adcb029c13582d4adc71c1c3ce56e1852244921a6c34d1d124ac2b6fc603097e14aab6ed3eb04695b661b0934aadaf178442656d588c253ec36c56cd88fe46a2b64c19d0b4e2f9ab62c125202d5ac623f812304755aae954852d2d4f065cb52c6e911cd5a8e38a9190ad3f515c481569b8b4e184ab43c117002d597e22885e92586588c11456518bde5302b22c7750ede190ab1ec5a7286558ee2ef9436ac474e9ca79944eabef17cc36c551d81b254749db531b887e4c6c24655df88ea597aae4c5f10bb61f242575031a73240c4a165597897e42caacac2ef01d604b406647e98fd21bd2887c715221d560e21e94ef0c55557e40292c8900307dc400848aaaa3425c841554d88c6552e21c963aa9371184a4d8234aa87118c6de512f833a44ba818c88d10250c5e387870b0c850c4e189831708690ebe1d983af206154be7da83b11f51540e054809d005553ce063804d002d539612094e1885208aaa6bc06d028a21c2a69d4b5274540263419008a9a31b043468642891f050c247821ea983176c30947f3a5921fcca0f54578bf2515aa4ec803120651b2a31c5e506ca518c906547f89064322a3ec4b301fe146aa36d41f27da518e067945b8d924cfaa2bc46f212e244406a8793020e1ba446154158a8a17bc2b853fb836206ec39c53f38c121c2c29750a18f02227c3bd4017802e4282563c017158d4b8e00b92e2a7cf005c9f94d87802e361a279c01709e5010600b8040913b005c44e53cb802e552a39ac0170e694f0e00b94d6a067005c81953bb802e53ca0e3c017038d4ed600b95de8d7b005c35e52f5802e4bd21ccc017073129ae00b8a6aa69b005ca685347802e515a99bc0172a5d4cb600b9550a5a7005caaf520b802e482a196c01706594ac600b94e0a4ab005c92a52ad802e5392922c01728fd470600b94c0a2ff005c9a3480b802e202a36dc0170db51bfe00b86fea2df005c9e1515d802e4f2a8a5c0172659208600b8820864f005c193458f802e163a890c01722fd444e00b916e8c87005c321402b802e00aa2a0c4d70a820192168c04905a1431e2ee85f12c4540f6aeb8d5ea05b151468ac5e11a293fde92c83dd05413abe87194469a570f9ca614c7d87de56525cac72b0a312d3632c8a78950b3abc6298e0f2c663a7a53fd63319b10b2e34482cb2b2d29e639586e694e74d9c38e93ec94e3598c42c4a678e4e589252fc04700de07e405b4a5d8c4a1dea52dc15b219210a41144a558bfa1c548959511118614a43bb87790266132a525c5e9245e28fe8ae823e943b118421e85df141f540c10f49e987ea55ea4e4c16f0435271628f94150a3526fe47790992941267e00b8323063e031c890499388ee34aa4c4c433085a0e82185c25906151ce600b80e90e7123de00b80f111ed25f65a88d1b07ea34924b7d14b12dd25ce00991c092df39cc73e85a3173925ae1f9841a92cb2e049a68b82928b041c9d2493f88724cda49ec3e5083524ce23195f0924f048c9da48c588c617c42ee958290e74914457464988720fd4245464188fe4b4a31ec43f237518e630394a88c674404a59462b887a251200bca5b002e18ac53987ae8c57005ca4e87aa8443112c1104517820e0cba252c56d1fa9005e00b90872a9906de23881b689470ff489244a18be24cba1a2c47321dd0afe2279374855b03dc18e4233888e52ca0dbc3fd109100a6237942c804b231481e82ad2059007e093834a802f18cc31584a30052007c00b863d0942009428b823310e64d5c05785070b3a16ec15f949d14aa1d543bd827b029e041c2528345124e19240db8a1d20d629e4507874b1495129622695f725610d1652d8a67222600a400b8193068a101410681970c810d1650e84a525de26fa15fc4a3068a18e431582be90e708cc28b83450c7218cc31584a30c7a1284439897d0bd61144114946d040e14243589375127d21ce1a284a1094624cc43992649267145c1198a5b14ce27a425085eb08a22e5485a8229293a05943648345094629e453f85dd08921e24ae092150a5a240c4cf81072b9108ce11989e8924f048c81a8475068a18cc091834d247a0d2c21692ad092d08ce1a284a3231e128428c86c90a5a041c2948609242a145cae0892714b6299c53893e70b3a08cc4e285dd08924fec49942338b3a25bc119896b127a25924b7ca5d14be24f62ee8b4c846706742ce82330bba29e2493ca5b14ce14e449395431279249e38c89270a2e25bc4be42bf8dce0afa4b7c0cf068a128c250896f2c7a) (q (ReplayFast.packedGroup 6 0x179448f8463087a091497889bb27a65b749068ba92b060d9442b81970352193484b89110ea608dca239367141603043b287610d76234a4ebca7504a209541f283df07b6065c214847b2d7a26ec5059659046925c64c68a7b12e218ac42b8911130925c61278a7514ae286496c83ef0ed224544eb8971100a519c4f249d787ca256c50c893907da271c4e9498594ae4b6450c494b8bce46024a3c857212e24444ff481f91b61bd23a9c251080256f421496bc86030c044eb83e5131a106c42c8805259229d2180c9d707ca073c12783010f621eac7dd841b10b2201484f8753103e00bc534481fa83e4fb4182802f13bd1d4e0178984860309541278165075210dc4eb840d07fe0f941b782ab1f763f7c20d8adf10ae216440f8805213e23b44a3898d1fbe093c7dd86550c7618d4316863f02de27941808fdb27da1b9c3a9879f0e5e1df47f043018caa00541278023060a0c044f5941f020a1d4c4d087311095251e127894b128e2584a0f96cf27d9275e00a801d004e093c0118d87074e06341278023002a00746c3886f2c5218d43168251138e59ec059810523fa25e6395851c92530054011810512f224a498889d69eb35bac7ac89ebad9e3d4a4d0c45d08be26841a389ea8713162421083889eb70d541c44f558bba55a25d4d5fd0915281621e92132bb527fe06a8f6126cd273623d825104aa072c9fc49a188c211744d049a78e0e0d221a3c25104a611fc1a349818be21e4a4aac5ad2981254631a862d04a2005400e824f016e1abc16c45858bba582a1ddc48321ad0ec61d8895112a90ec62c289811409073e4d38471139a0ec42398475003a009c4ff84090816073c12889d3137627dc4ad828303363ea21d7cba9075e54bc7d543af87760ebc8134ba9a08a0ebc7da49ff849e269c2148f6b076127364d3847114310ec64d384710c5a18fc127848707621d5c5d489d713fe27347a8c25920352ea64d383b1090e11cc4fb862d0c7e1d5c4e98251050640ba1d8c9a708e2286424389a708e211dc23a86350c5a18fc3be875720d60944817801d004e0eec1d88fb32086103c0e74a798bba48a2528c2e322a5269e4d3849521ad15962b29052934f269c4f24a118e3a1e4a4d3c49706a2269a4f9c6350c5a1ac24d3c9f3089a11444e9863f2c524fc44c68a0b002a093c0118a51138e0414508893901b2269a528c015004e062cafa895a94233d7c182901a868f048c1a349f3a1ae113450889f2948f3c94157902694770fdc4ad4a119416093cb3789e493e7274c24a863b2c522d347ed49f184a60954227843492a325440bc8946930305b44c049d59f722ea47e782af1f89273e0cb918886ff0df41bf49c7815a21ba4d8c7bd2a1926a6402909f28d9266622e845f13d525de2308463138d25c62fa93430f7a245234dc3552a4116362318589895e42dc324437f86fe54da2c2c16f02e625da2c1c5f7033a526a2a7c5430ab1088e3e9864a8277110cb1740d78272005400e802301ae16144b887410276361c0828f528277282c4d489710e82161409d80d702720054013824f00460dbc34d80b3134e04144d885831f86088c21481911331088e128825507b60f6486b85890b1a1d0411191ed0a9e291a2c1c251002a009c12a8191133210a41ed858307b126c609c824f01ae16144b889a7135204ec34d80b31361272e31a82510c7e09541ec83df08fa1dea4d8c01506de009c0c88023002a04142f58251003a009c31f8255133210a41ec81d10c1653b24d3cf5106fe3d5234dc139003a161412882551352005405b942312e21a6c94c81bf134e11e41ed86350c7e29e43bd49a7849e1d047e181392ca6272c4e7810d134e26c42d29193136d273e4f889f30b4a464c4fa469b8b0a094412a89a90272005400e80b7284625c412791a32ca6272c34d89ba93973d9c1bf8f62935304ec2c2886e93330054011926f020925c64b8862d0c7e1d524b8c023002a161409c80d71eb6041493a899912e211f423c96531ed226a4b6589a2935329d453d89bb137e27da4b8c023002a00746c3824f1f8e3fb4129825512e126660118015003a361c1278fc71fda094c12a847b12e310d41118f8506fa282a2c2c13b0c5a18fc1ff87570b0a3f7a3adcfa71475161609d83ff090f29d41e5ca0b0e96291a09dc9d302760d464e58fd08277274c09c83ad00cd035e2c289d306a2279406c80cf004e18fc12a848701ae25d42f586090eb6175c20393690a99035e24380cf01ae0d444f280d902720f2c45f813b080e3d94086875b12d904ee45f847d019e094400e802704aa0f6c1ec8f670ef204ec08681d11e0649dc4b643cb9fa211f400e8023026e4774316824f0796521438290f32dd5121e1a88139090e08bcb2994ac8d3704344fb448786a2279406c80d7019e121c30590a9019e1d6cb734487933625b44e385eb21f611b44e0822b0d36268a1a8c9e501b2035c2c280cf08f229e48858971090e0d444b689a3138e17ac23189c104561a6e22a899d219e26a2243c24f08061a6cb754351945a10ec230848710ae0d444ca8a810bd608ac22a8a11219e29421a8c47904a2094c1a84971819e094412989711332275487d846f139e51041a8885694f311e412882530e2a0d2252aca550b7a464a34dc63b0c5a29e4b1440d793ca033c00a8027049e035c34d927f2006) (ReplayFast.packedGroup 6 0x18fc3cf834792a227f4a76432f865e062c3d8432f8762594cb0042458c5a274c020863f1eea0912180c8ad12a906364e9804103160c047ba8a75137606341ff8a2d12b62864a118a7a860318b431f82458eae121c7ef418ba10e073a020c9d30c7618d431682510c7e093c02081cf23fe113c06786670d923ea44f88da308ea124c16b872b1ece460c7b4917712ea0cbca3b89fa8083263451689d30082091400a80271ed60c040c58a0b087a093c7dd8f7906fa05b41c18ba912c10c06129824f06021b8c8464301887a261c2468859213e0c043d58741215600bc4d34245930e28b4122804113a618d43168251049e0d1c16b89c72cf626347dd87ab0e521cac1d88fdd1fb6207449a4347931a0d1c1f2824f087a298c2ef8a7506ca48344d896cf13c90d1e2038a18848b01044e986350c5a094412782452cf60f942038a2d068e0dfe9d887aa868f263421e848b10ae2444531898514da29ecb458539127109163d586350c7e18349d890a90f025952020c9d3008209141a3845d134224a21a3c1cf06fe005401189d912f628542338469134628d4ad38347020a4c421bfc999132909160e780d7048a0dfc495875508b20ec44f6846b2d16268a22cc1cf01ae24ac43783ff08b10dfe0e780d7048a0054013846106fe25b44ab8923076221bc20383ff1292062cafa899c86ff117c0e780d7048a27dc1a3c63b0c5a005412780232b4e0ec449281050dce3d62122c24508c625dc4db8347128509164958a3508de11b44d1834713d9010612280411459091622d89f08083118c22f845b048a12140208a81293627ea020c98d0c6a18b431f8255049e1ef47dd88590082106c1bf8a0aa9370ec43d851ff84a6093c8ff81cea9071154b4a507fa26e426483f547f88723d8286bc0f90bd6182c09294e4933703e4a744967802a009c2de819092af117c230899a8eab11f486b418d8c5a005400e863f00461d546c3818c92a717ccb6a494d8b3e44d2469c957087e007401381d512a6477c4b3910b25b2253448e89c111a551f62f0960aa8f716f489f4f7588aa3dd2a37c6c90a3d51b62ee931a948f09441278a472025508e21f8c7ca83709cc9e5541585ba012416b53f987a60f3421a469f80c2030434f53f1a97208fa900c36726ed476e02392010056056c2ca4065a3b60192018c4d300614a5e15c9296a53f01fc944524ba53e1c7492548eb91aa23aa9f3c4050efd4a4e11e823b0ba253821cdc39b25254e5e009800f03a920763288263103a506a9b6c4492d8e1e229a3c5a70c894cde457963ca5a7244c880963ca55b118c2f8962aa5334a1428e527f887a44d293bc43f29f5078621e885710b2425c402908303c208721ccc479073149d62cf9414a4871834a3f51dd8bd651f24f4c43913d127262f189c89fd70fac7f545279182149a8d3c4812dc5128e23884a280cb135c0324d0d8bf234328c4c43125590b4632f82d0a2a71b74a3d51338882598217fc30505fd0dce2238372850f0924143513181fa4cda84dd5cd29b93a2623c94d888431084af343999d120e62840c4812bb1414e22f9396a08b11549f345278d1e149a44ed3471139107620e95e0a05f11248d3502784aa4b4a696c5350a7234b280dc75f2261400e30195049f9f4774b4388be9f870bbca374fb98bba35327dad1330c253ece07d954e9f5710a4a144fa984a6095423b8434954b2a9442c4fa7890210d27bac40d2d790ab622b82ac928f251c9e94f699ed23f727b5c9870f613da67b4879b0f513da631d863523053d9e129824f01f60c727b2c3552ce93d8e483852a90df18d4316962910de02c435749f193e2073a7b0c4612cb651aa7afc43d08c217cc246813d21350ec612882530761368e23989f094d310f49b64a4d88765b5250fc05300d127f62db913e93eb08248c049b788c6117c4fe4995942a11944f64935887a123442b8859212e201410f85c90bbe26dc4fa86d91269261e1228a2c92eb25d44c386ef132927360ff820b0b29272e37788e6934f091453443b18902269a122c9cb048a06341d849c192b60fbc50c418d8c5a0054013863f049e0634a8743b194ea272c1d8898c848b09144e5898d0762263412289c108c6272c4c6862d002a009c31f8255049e06343aa83a91b461e7c53d49c187ca518a122c9cb048a2634526846108c611744e08a81139a287a526c3e512c228145264da387ca114c53689e52d8e430252bc4850f5127ae2fd933a939709144b8c5e725ed0f2e06792d6848b0f2c53a8245131a1e7c4b8946308c211744dd92f1143125c61f28a5714da27ac4f28971141642e41f3881114324bc44e589bb032e42024f5c5e51a4e517c230845f127227ac4dd497188a625c21e5c3cb12b52b7e4d48858879726341228a750796368c1dd879f0bca29b456f89e508a659745054adf8bca534c56f4da3877617941fa8a0b08a627943cf8a6d28be2b7e693893908be27ae96a89f68797007401381d112b60f2c1f283ef139628621e5c95b087a295cabd89ba87630f2c1d8953693bf033c99f49d787fe5b824b8c255049e247e1d194970741234e3e889048ef711746d194668ea7180411f4245931a10f431a82450c7e1dec4b88a7b08c6247c53a8a570bea275c3a9895b140a5534315920d1752215c32689110f264d0c35d87650ec2520a3a9c5f514ea))) (q (ReplayFast.packedGroup 6 0x162624c849f137a27ec4ae898f0b1217a450694552772059450d855910aa536a4cfc9fb131d06562fb899f032a454252dc17d090d291e0b988009477127c24e85f525be4b62519c3ef140927ee524895d0932127c465c5e302de232caed494b929629da4d0c77f0ed23f824a5c94b0b3a16dc2de8a33134229244fd84630b7a16dc2ce8499093e12742f08a5912ba263c2fa85890bd22834a2a8165146b4a542ac49a1934229244de8a5912ba29f44c7860109065734b0b8383141928ce2de859d149228b650a895c929726844a589bc8703179423187cf087e127c24e85f510a2200c42b89032592507c24588ef0f0e599c067838113f21b244f3928f141928662f285e3149d22564c288950ae128562f28499093e05bc508c8cb288927ee4fd87a3145d224644894b29417179424c849f0ab205bc4ae49fb945e29dc5058a110c02292499d85b70b7a29f42f2821714b225742fa89fa942326844de4a0b934226f439c898e93f7127c24e8851100651144c749f7893e12742e78819046927d640295da93e7041c11b881712360edcae049f18bf229f24f6c43f2c1612342a988592abe263a4f2c569261d188636490f68c3f1184310861f122a204442c9447046a47d49e949d9819e528a4e9d5c10f2e46fa4d0c9a12325271e3bc8596938302bc0a449bb897e5aaa4dbd1ad28ae215a4d8c1070e2a230a4d0c5bd134225724d3c5f7133e268e44d8819005126862db89a114b216742fb899f113620648a8819d1492127c24e96d714661e8c3f58a82934316dc4d085f714b1268644a859d14b2267e24f849b033a15c24cec08307ee07da4ccc44d22e5265630495648447118c171843b04452636177842b06ce0c7c86a804f004d251e23c82910692251c21983e51de52296452897c930f11949ac4985893a127c426497b896e45aa4bbc479271917362d684af1a2a24342e6888f12a925d621f94792ad125b64b683eb07de38024b6cb8707ce2e824b3c0791155258637f92110199256e7128ebd0e963b924abc04b0a0244724a8c601038e08fa4a4c5f10be633b24a1c60b0bd60c9c49cca5b0bad24d622895de9257244484b8709051a337406a87eb288e041c0cb875f2a0a14b493d955921b64752494c6e321ed24962f083e912470d549a948f790ae244423185f1142251b2469c1230695227644e88d3165605e45d348d382da05cc625489d98422df40b78e0690e31cfc2e9851e90df05147b84015802a476a40ec0151f9d202e00a94f28fbf0054a814781802a4fea3adc01529a10c5e00a83168eaf0054b224755802a588a39cc0152cbd1cd600a899e8dff005447b46e7802a1ce200bc015002d1b6e00a8ac68d7b00549714667802a4112279c01509e5190e00a889c8c7f00547e6463b802a1cd231ac015206518b600a93ba8b1f00548ad41c7802a071a243c0152769116600a86bc8777005497a43b1802a29aa1c1c01526990d4600a9130868f0054996432f802a5572196c01524150c9e00a832c855b00549584255802a4912129c01522fd094600a86da849f005437f4245802a45ba0e7c01522b9035e00a914a816b00544054067802a0c9a01cc0150b1d00ae00a8642804f0054015401d8bce03e4991933e802b009c00a801d075a019c01c8027055618d49f2824f0c5a1ad426689f30e5204e47dd82451fb63f74280924b1fa5008e38e872120c9007600a82ad0046009c1558416802b18d43168251004e093c01282ab0d6a133435887290e56008c00a801d01ae291c809903f208202d42808139249640e206bc02312b6009c129824f07f228ec5168a0b211a073a011c02706a2009c15586350c5a0054129824f0046035c01c93e50d6a423412a832f020a0914280851c865f18d43168027055600e435a80af0489095606b862d0c7e09541278455030a56e206bc2ad01ae28b2156c49313e1035e06b8245804e0944127818b9f763f241578f0081af121401382ab08220eb40338027055618d43168251049e02bc35a9148808313e490d4039804e093c1289148804f0ab4013860f007201040c5832f068e09143d583bb08aa24e406b841313823f421a3c18b0c1e115c1dd87aa865f01040c58a2c84c711b4852418d8d5a4f42013c03913a601040c58251002a0074013824f14c617a4300818d04c60ab41a3822902ca48bc19783e507060b64a00808113fa259c1ff959f047e116c917859d14ea28b421f880111a50e0e020822910ee2e521a3c041007217a43008429004e18fc2eb8a4b0a990ab601c8fab2d2a0102131c6010bd20ab413189c6855b17a4156842904520cbc104922e865f094400e824f05ae0b543568871245d0ab63008251049e08fc8c0930104020b520c6c9d3008200e430085e90c6a18b4128824f031a59ec131c9f5045210a4980922e831b010401c818b0f525a2c31f89d3008200e42f48601004e0d1a01cc04113a60634122832f01f2010412280390bd2005401390b08073094c020824f13a60634122832f055a18ec31680390dce2d341c14039848a274c020818d065e03e47ed824f1f76274c020818d048a0cbc09c82171ea60ec401c87df04c50ec61278f58870758a4197818b0706520c2094383865e093c12882d9016218d400e825508fa0e0c1f187790b8a132c3ad4383803a009cac081d0865f0cbc2ff85e9004e) (q (ReplayFast.packedGroup 6 0x22ea192d2cd1f750a2647b91ac83731d7c0db400baa660c9485d4005929624ec002800b0932177c10b8a2f051228b452481b913f2117c4f68a7685131264537894a831f11f43bc89fa800b001400584990bbe127c24e818f24ba17bc49d944d14b1063e002818f051229645358498800b1fe4002893b831e26f2002c95d093229dc0028845127625a429c895892d31e8424c800b142a14e4521495d801629dc0028969142a294a498c779036d173e056814a831f002c24c85df13ce257424c85f30016177c24f849d14ee112c2e7884f130a203448688af043e42ac067818f134a288c6d187f9093214e42998931294628da4d2c00b093a127c24c85df0be6173c3e8866e92bb12642f980050016177c24f849d1506112c2e7884f130a203448688af2156063c52947f9945a1262144d44d137900161448005093217c400585df093e12749e0925d10222454537944d137a187e9b38dc101a90a2624c85f10016177c24f849d145a4972002c005145e12642f8800b0bbe127c24e93c124ba312c4068859087a118c245908503d62572002c1db051226944de8499093e127400593c1122a29042ef85f124ba10f453180050ff2187a4d2c4990be2002c2ef849f093a4f0492e8811122a26949b38a6301aa1ba4512892d820e49ea144ca172d1a285c24c85f10016177c24f849d2782497448a8289125a14d4510950113de11b450d8a3c85131264005849f093a4f0442c8288942f3a2c24c800b093e12749e08859142e0a2621e8288942f12642f8800b0bbe127c24e93c1122a285c4968469147614d45128a1b14413a2e24c85f10016127c24e93c1122a182c092942908b61e4c374852e9b471e845214c4b801612642ef849f093a17c42e74b95819e51ba595c60b024a14ba552c9c304812a0621e81ab0bee5b72532c46106c906563bc91a6801706540058a6493f718244fd4a7d8bd6180cb6f91dd0bae046c0908549004d29ee30396df0bae47742a48326930711d43038983209128d605384ad0136009a4c7caa50c91002e005898e941b03b407f8026801729dc4a5800b145927de368936c92b325a43d08958903b120c40e400b929628d453e8a0d149100160058005093e1274230885113ee215c0d683b3091528362ee849f093a29bc9d89273137a28342f9931e94df2964535c59f1491298e24f849d25be298a4b0d37d01f217acb36817d12c1298e2378b2a947b28942cf8a22946b28d451e8a48949f0f9c4ba4a3da4e617c42ee849f093a214451e420f830a0c3c9b286ff037a02541074a3d920612bc506461f893e1274426861e946b252c516c95d0b5a292250dc79314171ba4ae0494b9296126453b85dd093e12742f8925c9297252c53b4983901608fa4a5ca7d0932252c4c189bd2d1624ea4c1c499141628344c18a489433120c3bc9546941714e40178a6e93f71e7438287b093e3469c3d849e7893e12742f9925c93c715240e181812471252e2f9894a93b7270c9494961845610a44e1823b036a258422c49c3823a045c01349b388ea0d1a4d5d07321b5269e23f82ad0475260e2f089fa92c704749d7494b893e12742ee925c912b11ec8c545898bba184a24dc28126f5126653281958b12296424c898f112a17d40ca87a51492178c51d8983130a286c481891514ee29bc24d932f218227e4b0689e6912b258c0ca4499832a1e8c10b85e9247e059453e89a7032a22545248a770bc2252c24c849f093a28f42d08a34934f162452c4983893e12742fa885092c71e8c53e48958b1217d42fc89830e7226ca24dc589129628f452c895d14c617d44d389bd274e065c53b85e50935162644a89db032a127c24e87a3143216245298a4f12c62a044d54963908a06522c4c9db2326065450c87a30b72167424f849d0b12258c541888910a217e442289c28b13127c24e8a0b11122144422858893b7263c0ca9357112b24ec44a8a48933f515ca4e4895a32616e42ce8895145a29da4b1c5e3232616e42ce8499093e15640b78962912b263c53b81950bce48fc0b290872326167424c849f0bc2156444689090bc206544a587a5112a11243c486d114dd22564f1853713b521e626480b68b1327c44de4195832a28ba24dc49f093622521c0c59d232506562f3858914fa17fc30c858914fa065424f849d14ee21e44c785e5070216e452c968b137a17dc53d4381870221e60ca8a770b3a127c9be969502ca21e22c4c195093e464c2ce858926fa5a540b28a7710f311545068d15149116268c9859d0932127c24d849d131e16242dc8a4914b2178c2fa8879111a1f2c2ac85570ae215bc0b281790e82065c3af8769141a286c1b084011d1516268c983818b3a267a00ed66d0039065653b81951276464c535879f14fa29642ce894b0b860e045244195832a08bc8c9859d0b7229249dc8a1b14ee11742f08588832b29ac2f39193032a24ec4de8a77172a15ec8c64b958e0a1c2453e89bf13f126c62f0931a832b464c2ce849f093a24ec52c89bd08c206542fb895d149229dcb6b8381102226c453e4b4d80a2429a1c0c3810bc227ec4c7927314192cae4fb8ac78ad2511a540c5f914f72144a4e4a758afa464a536cf63118529ae49d8a6f129614dc51e49b18db208dc4d889f894c729642d4895c93f7126424f84af0e9645924d0c78d075a268242ac77f1fc1) (ReplayFast.packedGroup 6 0x325a7e7c7071fba304417e87190f1a0ca4a3685850c9a47cca4088d0896328f419289530f6230442584a3da216254a386ce230e963ae2258d46d0d921c1c90486090e1a544c2f595050eee095428c81330a5212c42654a2f8d5228d49e749539da23a040f78b0f0f62254c5878fdf147a28bc7e74fdf961e28f430690a914763f3e3fc8fde947b404c51e90871f9e3192517c463145d404e21f84830c1a477c8548a3b28da12343648859100a404c632941f019e0d1cb0284b30a3928ee22f8a3aa0270d1c803c4572d05254e21f8ddf12a633ca7efcc650bba1f3c6cc4fcf887e3b7c2f893ef1d69235646a91f29f9b4304453d1b3114d3dae50690fa9ed3438c257448781d6174c243845902c50c961928e811d1707bc23990dd1ca328dc6cece1f0e963ad25f9d225255e0d124c2d2090c124d742eb480f8e2a42041a244db905621fa213c7bf10fd0c960f789851d020c9476881ef161e136c2058405101e377c6798d991c3e39342358426901f421c6ce8c6489b707bc58784db1bbe203c6798bf31b31203e632927319e6387c75a95f7101e12ba26dcddf089e1e841b19087161e319426d8d9d9c3e2aaeb198eb489b71b8c2ee8373102222bcafb96b70c250dce4028aaa864b3b445878d9d064a0dcc6ef84050816112c3d084da86e7377c58783251b3a17743d08475161e43747e88edf08da366417180d906e6387a26dcedf08da366417193b71006212c72683551c3d0c966ce8e5118ca102c20784510f4217ac87d93e7247e3f840be81fb04120814506923d00ee01e41928f9b1fae3c047e48fd5055e136c4114e5198ca368e23a89209b3b11d422784970c160d1cb40810115912fce53795f6884f57dc22482e3084d1fe6305966d0bd6250c80b87f929c926164c28ed094df47949db4a5792b628de3ac8fde91bb061410848cd830603f4a2546db820a312a0f7cedd03de2ef22a9c72f0d3d07be4f68a5303de295c2a986db1bba57c46d188568db736748d68e8b10ad154e21f855310b2427c3cf8a6f1dad1a7e37a88dd10f5154e608848c84870fd470f41ef961e27b4529869f0db639440f78ddd210e10fc246885710b226a4634945717c907be46686e9210e0bbc09a8243258e065c0f789a910b2106c8d68a3683df10fc6348bf308c6020c1fc841b1dd2216c2e487ff2c1607bc0fa855318a939464f68a530d3e1b6c72889ed0d3e18042f38135048614acb2b95609ca310fc8438e5111da3daca314e5198d23da45f248ed88c6117472847518c9a1d44476887c919b04d446146db9f9a1c542ff912b22a61ddc36d86e50bce4634461913f0266233428c4fcd8e2a17fc2f394c523193ea6134908c9ed331f46194de182c6009a6eec46308c233d26cbc76d114221f2608c46119e5295e885869f94a62c3c4f6869f14ae37746088ca51ece10fc246885728ae1e7c6f04c118f3e37848d688591352365c6084ddd8bfa1e7c6ee85e711de215c74582e3161e23bc42b883508be3da422f843f0a3e1b247d4931a9ed350443748337021a33ca6eecb0f1eea31946cbc601245e298c8ee89431aab14ac27c8a2894af1a7c52989ed14ae377c5878d55161e23bc42b8835212e17f47b38d9719e20b8c08686d9066e1724374931b2822516a6aacf671b32349c36885e11ed2338a52bc69f14a6121458789ed14ae37746aa945f18223f343d44a5794a627b452b8f7518ca3f3624186010bce24e453191dd065d3eae36b88d591aa21ea34fc69f1bbd3ea62e485e12daa338a34fca5313da1a7c7bacadf11dd1a7e8438c64800b001434f47f3800a1fca36ac0050da90a1e00282868f7700143dd400d800a00323e1c0050f851ece00287b280130014004487b800a21ea43fc00510fd1f0600287c08c470014311487d800a21f23dac0050f691efe00287be8f6f00143db4f6b87de39327b4c43f021a42727b3c46108be329269fc45712b1294e5298d3f1d013d4e91081d09d17325ca2b8d9c9b7f11cc22782ef239e48b269fc9ed18ca34fc3d1949d1b4733cca2b8ede9a7f4e9ca2784750c02179c0958d3f019e51dc364851900a243241934d3fa32618042f391052136071c25985c298974cfc9909104969f259c294434d82da05bc708424f88fe1b8c22982ef28a24a3ca528101049e54e41a6454f8a32175c253854e9507119c0cd8a7782de4722529c9ed14a63a043d289ed19e63b5c84387a31dbe515c4818a6f9b323ad4535c449217d298e2e1919294b311544ac4a5393da1ce47404a498bca4b92521d09f2266453a51ec8ef235a378251dc45d1b7d28de1fc8d3e945f117c6f04a2d855a4ea2512c759200d288ea5290a0944357441c14a178bbe319a50ac3ef292523ae8f988eb0ea127e621f895293df3d7c50e49eda03a3b424c2c985161d279e2e08fd6937b439c45749a5820643da4c6c291169e041c9c749858a723b5a4b4d371054201ec91e495da18242dca2049598bd24b0c114804d129711ec4a880c723510946128898c927711c4201892087830f0489b491f88a609a41b0891e91ef113c44f83fd04aa09d4a7148bb88c6422c99747f981da116224fc061021e037e402800508961794964821f02a600dc06f42c788de425c48882c7109512761b083ff1de5126600285f908de10e4246885712221e4c3c886770b0a51b447b87450e92)))) (q (q (ReplayFast.packedGroup 6 0x124c227902b27f64f64272809f059a0c52272c5c7097e180c3568ac909ca145439686fd0e0218fc2899664a7f7171c0558ac900a21392188d02b0eae103c307889d0b8e124c227831127b7027c05582cd27b20c568cb916906390c463ab840f0c1e22742e384bf0c0640ac24984090806113c56493db21fa465cae0807723b2166c2e99389062a0c4428c943111460b629edcac9092604049ec505d8c6e4ffa39fc7590e7d40ae3ab840f0c1e2274b6f85c6913b1d5c815908709261d5c2278409081e2274356905d097e142c04f86e32b865b7a44ec89d2da614d45d653d98c0608fc0e18326a057183c81587a6a0bb113c3039049047e070c9ed90491592031c35e80512a4940ae3ab840f0812421c82e8493080618149ec96df21fa40ac25f95c10b2e151c8c353f18a9244849c453d9889e412411f81c327b24f6e05582cd20260914063831ca7b3412456480c702021af282ec60f113a5b4c29c8baaa05743f4acb42b5a076417415a902aa7a34d3450d53bb80ee01b416e4a3f88ea181c51f53b584d60b5a9d8d639005507a6b4c81e903da07ac77b4f299022425c402909f115a4f6277dcf2903ca3bea9c7c5ad1d314e3613494e321952dae5b685ab16d51996191866506394db6301936d08694e26b238434a6f3113c24b82dd08624a1418f4879ab2e21e4859536dac8e16442ca84c922314d762dd9596a6a711142218c46a69b112c48a93db123544064aa910128894cb63848f1ca63f584c19653138ba61462988c60f260300bc3d852f5a88a2c32971c6910d0a142a96fc46308ba332a961c70f062e1b74a4a52b1894e1472957c45d08be370a954ca1b252b313c2d58c5aa5271de41ef41958c0a06528b7d16f1a01492e2ef85db187d48e673d8e052a5631228edce3124963b2a89dce65187a54ac6fb4cf78cbe1aba3abd1590eae57043828f148eaf476c8ac8f150dc6180c38295812c0214a426384c922761d5c67b92388eaf454c8d384810eae532c933c6a924cd476e8ac860f23b64614ae051db8c1e476c3d55291ac663aaa8edd60722b14106301859d15822c7c8ed96a720814a3e584952b155d482e307920aa49754ac63c52458e0a5702274c4e9161948f684b891116030354a839366913b02fc7c0853511392b9eb198b1c954f2abca958aec89d32acc5789633164113765538b0115ce58cc58244d189ba13a4268953a89d33fe42748f0689bb3fbc7f984dd1e0948e628e92a7064148c62949233062d489e1f3869a9d3f383c62981791d3d488629c8cfea417171c905521b8c1e1eba905c0bf2415484654e8ab9157a58cc561520b89ce47fc7c0509da13a03bc01351ffa7fa2aa4549816d15d147d620694529f4f0bbc7d351dbaa365b028aed15d1151475658e8b0915da173454b4a7b8bd629ea7f2c41312da3f928e7c075222d46fe22b8228a2bb17ac08189c492db45744b68e38a2ff2dd48bbc5ad1ba945ce4fc8ce8a2df3d9c674515d92da45720e6c1cd038a009a8b2d581082545765c983f51be5456e72f83ef17a1453e2e68e76a2973804749874b1ced44de1f38fb4a267118c4569227116d44c654d85ad161944ae54c85ad161543962e99290a1c72bb42578b08a1bf2c2458e874b15d942ee85d8b08a1ab2c7457695c9161142fe1b083e28dbb1b9436e802aa13b427401350bb8b5a2a5a85bc5dd0bb62c2a852c4630c913cce2e393bf0b26439479950a1895e2eda2e6c1730b99427689080cca1170d9c1ec473f8a8e1cfa832c547237d34ae21c8d2a9ebf06f47af40fd81d603f2822cbd30b5a3b2a4a2c6e9128941062cb875f25de041c954503387ea16b47da50138862573489043bb877610bc9bb40c38b76030a7efd31326f2264a7e7d5c527c93d9e3a58cbc9ebf06cc0134f5b964212bc5784eff8b76009c3ef93889db71d2c5d94e8b87d63d6a728c32d1451362e17c8ed099eb362c28c4cf187ea05b4aad4c97a1a2483a121c2431779304600d84ca947b454c0154a3b905e10e422f82e329f2598a07ec0fd004d098612f8261084d28760d687f78fee00324d7c17303e5254e04183f703e9203e177880e879f0f3c39d8efe91ab193446a48ed88fe0bbc22b90070962269c156948d08b112c60d7817d27e10c96221821e8017002c76e41ef8c5248c2005c00b1d160c9400587a50962002c19281ef0f4623b476d899f19e123b65878edf1bbe564467941ef864a179c0f7800b0c0211d49d395cd0f4606bc46f85d70a9a5b6c8eb918c91bf16f499d48a1889e437a258c4b118c91c3639e854c80170c940f78b0f1142237c740843f12a61c342f2843f0c0211fc9788241047e23b409484592c161f3c98d848d0e821b2442c8805241e033c6ce800b1b31254e74081ef064a228446f8c65221637749c28d9d2c16178475a470d9bba1c3246fd10b1d02237c4d488592b5233ca46fca5518c92286258832503de3a0421f8c6511423d9c38648a198ca10fc9788a3b0e1b2b7c24644b183de0c949c28e50864b12c4242832489633b44192843f12a60ca40f78b0f147a12c41b18ddd0a7251b42c2848d10ae425c4508cf50e1a08dc939813d143a31a2450c9110c9a29043c9872f0cee1aec37a88db11be1f04450824b135e0b1c3b644b1947a0c94587895309621ec47e78c1118ca10fc2468859100a17743e7941f1ebe) (q (ReplayFast.packedGroup 6 0xaa4562472789ba1af43ab805902ba113c303847520924ee411f95cd092e4dc40e18acd0e4e1caca44901304e6014c7b883208e4f211c33c47138c06474c29446bd8eae016422784dd081209a4848908f0862186c18f8551ad7e1cac96043ab8c8a4d9c2368ab6813b1d5c3d08059811e1d5c30183ab00b202743938fdf0d7a559c2e988c10d4102763ab8477089e125c1d587130b761d5c0ae8059159a42dc23b8603089e0f94202840b1fae1d6457a809d2b8a1ac432e8b1d16122bb42a88922813b19e404e80a903fe4fc49ae47138eae057402c83ab159a11dc22786b72d82125c7eb820b0cf1184637786448757016430783ab0f4e05743ab86051fbe559c3bc868f2a2e06dc8ea43ab8c1e1e9c3ab847700b2057422790bb159a125c30880bd1fae0eac8a4967f00da5b7a308c75708ee01640ae8acd0c0619e435b95c527ca12fc358865f0c22197432d90872b82137428c81010f2e3d5c2e991390b351af6abe86032536559c34795170e750dce981837289cb065c49844938dde5322154caf9153644c4970409ba2120aa202cc757089e4cf4272809b0eae113c307826b09264f6c02c426b889e1af202cc7570136139484384cd05560574249840f08120164008967d21fa570425f917d24c6476441140598eae102420790870c0e08fc0e18327020209ac25980bf00b113963ab84e50b2b113c99e44e581361d5c227860f09ca01b47b9849708ee11d438995c289cb026c7b9902a81375b7c04d44dd82ba475204dc757089e4cf404d91092431026e3ab844f267a026a0d9cb1915864dac590409b9ee61d5c0ae844f0c06125c8439049085e10c423b964909ca33dc1348f33013642742a481b326ee081c2ca875f09b93cce8248f3299ef0b5c18f86c10a5d13967b9860319ee139429844dd95621374274921108de36f42d58533160d3dce3ab815d081e1024843920a953b2ae4a958a9c904747fc7f08f7f1ee6208c7bb4f33a28e4f62798c5b11b9d3a26a1885969a5f3d7c9ae4bf3a2420c7238bc6a900551b0636086830e4a1c5a472c5ad1d9106f608581090f7d05763ab844f037a0bbc0ae936111ca24a43718101063e2fcc0de870911c934b620782dc91cb183c3ab81bd0eea11cc22788e5143f0d148a982ef0c060a543d3956721010a5617790eb2c920a549d8832c91cb183c47287a6938f180c98f48e58e2a06f2407c29b04a210d23bad1912d46577239dc6050f2e166a14ec5dd25c105763ab81bd08e60bbc227860f0eea48b4885871321ee040421a815d06ce0cb4744415d88e61c4c1779489089e10d40ae9389097e0a720aec4352912171c0ae47138dc61e9a14ec603053a04cc88c859b0e76461c4078344853b180c8c888e50e2659c48f8859a84a30da414e8250901f4464af7859a8efb0a6c472415d8c064db49c4873b02ba1df426385928eeb1d5c0de844f2c2a482438a880f0ede1dd41a2922d05861b749844847acfe452239ac77909451c9e94d9577037e271a35cd697036d189e2d68e448c231964ac443118866058c890421b8c0a559a0dec21b037a1d5c39383110c4e01b4308886f2cfe553a313c757062206f439386270436113c3078a1f15921ae48cb8075097e180c37195c10dfa1ca438085090a1618fc9bc85bb0a8e211c20a4311837a1c9c313821b0eae183c188806d1a5a21bcb3f873522920c8492795c09a5b01b4227944d015245a48cb95c3063a3f9c9834735837a1cd243cc54724610c463ab844f0c1e0c4435ecf31092d0c4630787a70eae124c0de87270c4e086c25f8ac9018e1cd433c8603089e0c44ae284fd0d624f9432f831f2b82040428c87970d7a174cacd859a8c4f180c31347358a723522393d6df04351846301844f289a546c39395c2862312fc301850b2a4a57148f7421b8c22180c3ab81bd0622086c227860f0f4e287c56486b9232e004403b87350a6a34ba39ac6790e561ca4ae5941106411ae623a944d2772105424b4627a536230429446118eae06f4188821b037a0c4430887570f421adc33c8d2c8c23230431343158c521ae2188c1bd1452180ca578045228a02e210dd5b3289a02f20dec1bd0eae113c188849708ea10c430184bf28821ab4b6f967d27761cd43938528837b1d5c2278311092e11d40de821b062a01b437195c2862b1d5c2278311092e11d40de86031592465c03b80792845086e3ab844f276906f63ab844f0622125c2188a29062a51040de847708b610bc43c809b210e1b8c84e941d063e19f4953851926ee033c0b282071fae439494a875f043614d4308880325d23ab243cc757089e0c4424b843114520c54a2081bd08e211dc30791950b8e01cc30188790a8e3cca18ac26b2b3906f63ab844f0622125c23a9441037a0044b3e80750dc60c520dec75706225104227849708e2512c90081bd03664272a25c49708e211d48a38a28a8831d5c2278311276b125c23b808ea32b02dc135804506421cac9da919522124efaa18c5470ef940ae3018cf7205601dca11c4e50a5140ae67b902b0a521a3c27253fd9312432a9ecc0b700e64f6267bd10919ed4fee318911aa7b3180c29688fd23b2166a900d62d2dca44248cd41c5838a4802815d11b113933de44e868705b9227616e8cf705a9139616e82d50cbe48da18ad1210e690c463ab840f0c1e22742e383110d5a) (ReplayFast.packedGroup 6 0xd846ab86b127be1a1425153f1a1662452856c0ad2159394e7298ee6a7df07043734e538efe394c7f052df82a24b7c37353078dd24c1a9f2ca7d04592e56092860b0a5e0e7c29545a98b523a8a513ca27172a0c1a51dc8570ead08664028a3b043128760b48a1c907720ec8d853db8c12049c9f147dd8f3a389206ec7dd01b929f607c8a7d13894f66171875727d2289a416c5a31059079623c81e4a73b04840a5538da73a02849c653bb815e54d2325c43f07ce290c325426585de09929dac14705e24ec60908026a73b50a4b628431035e06d422c80d726554e3e2319676a71b5b1409281af036a484e06b8146924f10f49094265ad62249c23f8123035e06d413280d70b9d212604a80268f3b59cc6a1468f88fa4494424868f0f394e260bf8187004d4de6134840d27f90bc6178932aa62f16ec98b424d84960934425536d8ed22e4a9aec44b2bd94d4e25f918f13f94cb6222844b164d4ca68168b86a63f1f1c00653098bd21804a1496c5024a5a3421494e5045203c40728157048a567c2865307820e46c2981c6ef2bd91c9e3038726a5d3041c0a752df82424e72963c9670a5d3ea63648fa8a5830fb45c952b58d0a526435a498984d2432c9c6949713114a362f287cea42754ac1f9921294e3117c1f3835514e21c0a944c3e706aa088a45cc8b9268549b608f871528c148c6092814c96532ca45cc817916f522964528ba0a19b25b486651c18f462f4a3f9c1530fe53e9e22b8fa687a30f448e0433f8bba5b2217dc33f05f546ce2ee9666a18b1b447ff91b306152636201898c8b97169c2f884690ed215cc2e58dbc90ff200c4068911121e56149b34573a5b206842b94875922e1f2c86244bb8b4e151446988af1116156445887ff115a224c650875f0eca212443f819710ea49d425d81f0a43311b465088530ec21d9421243998e120e6287ac6e912ed234e2f7969a87af18348d387070246234c1eb90f4a423041c19a4d8787fa496a19fc33f1b0d263623b898c869b0d34612817318a9361e78d948491ef11f42298361086a0bc4a9483fd2b4623dc6c381b700f64492905c9c30c9148062d38fb4a1ff10ec21c8d6c90fb0d841ff826907424ad497f409781ee0ffc13490cb13120bc43168097052e4ca2212c7c710f90e1621c8259144e10941c247e5834243fa2b9c7690ae51ede3db87e4a3e31ba4b2051efa4da38e2132c12304ca5ac28edc04702a145f6090917ca3af11bcb6451d5a5b2331a8e9c8451d29472623596c8a373215caf8519b8bba349a63fc72f0daa31fa8cac1950f6107862308a1483bf10f42ef85f308c207843098fb503be2f9a8c8d09f1ffd43fe04183f103e926be87f8ffe87d70fac4d75187816205428bec099029d43662318d0285270a4c1a541e58522436496341e1887a45f40f093d310060794aa8517da10a10f40f081eb27a545a6af88c9a97b310ec5ec5157824e57a24bec97d07ee46e28a3c5ad1c2d4516644825919354486093932c8f2b066c2338794a21f34146768cc11d16332a875c80523b543960cb91c8a1ab20141194af783362bda859c46d2d09427619f8528a093246c50d5041928a200a815c7a118f14086ae08cdca0272d842d68d8e9eef041c0cb93169ee712fc4394f718f4237b2370c6e129293d6e2258f5a8d1f1a3ca8b4f5b888a2f6a33fc67f0f4d3cc623b877904361cd41fe88490e1e545a5b5cf3116d52eae3078bab0b624e3a540cbcf0b5a3b1a439c6030ce9208eb69882283bf077c4394a5b88ce2a021d5c18314b507862ef81e087130fd41c4439fa3ae0eaa1c9c39f0725237620588dc9e67167cb2848a5890a22924ccc4711331254623d89509343157c4d04f118b46585a696c46125bd33de2f4947a995b01640054bfb89ea455a437c06d10dd2ea617792c693af11e44eb46d58c9a1b5257cc43d17512b0e23096dc949717ec525435188964fba18cc31906a1287e223951c87f70aec1fd49e3820e098a4edc45f08c232a24e1c45f08c6118465649459222286a482c5dd120924a65fd88b6920b10fc7da48fb8bbe10f47da48c987ea10e47da4847922a204430f42e988de0ba23cac16d23910ba625f8603212e244411b8235020e065c17488fd0dd21e542cd482391f62eb2407c4530f7a02e413484168eeb16b462d475b87ca02e23abc45f2be11cee2d695c88e4f091411f47038876241211ec0d70299062630389e3031203c407289c3048a08f20c4c60713c606244ed824513861af20c4c4550312089235ec241086203321d5d19f0eb50dce604935311e101663ab80590c1e0eac1b944dd85de203a1d5c44f05de1b8c18f892902021c243ba83450e5a04cc94443738c1e1d5c02c8473089e1e9c8878715143d0aa605986ad1a59026e884809b2165057645780b9a13e0dca04ed2e115f101663ab8059089e0aa404e872b09ba4374218831f1f521ca430180532a363c44464919a813b1d5c02c82a909ba4374218815d013a513402995a10d7a2b041d584c9204212fca3480b88d7b057458f44dd8eae0aa40ae809d289a4a3485b8b0909ba184c457909f21aa3d6a26ed6c320810eae2378757055251340ae90b7013a4104322894527ad0aa60ae875700b242dc04e860f21761af426e8727251a184c4568911211e2b8415483ab1942014c374875f017a56bc38987028553))) (q (ReplayFast.packedGroup 6 0x191445786ef100a2c1c1198a948d4f11b42f886a709ce4f4417185f109ce2c1cb6f86ef13c51a9e23685f10a724edc8208baa8c2301642ef86110a721a9c6d3461188da2c6489586108d4f11b49db8539100620145e68911115e3a62336c5df036a19b437e800b103a1a9c22582f9286622bc402909f283e1e2406786c9143e554c5e9844b0bbe50cc457909f0f0e1d0440292c902ca22c43ff93c51cf62c3469d94df0fca392250fcb65278a364a353c5df17aa36bc353963d0dc622bc402888b1d9a15140b789c90ab2033c958481d88da1c642ef800b143e112c17c94330c8a328486388af0de21bcc3b0881c943f002c236860b0bbe1a9ca198645194222b43af88930dd214a425b8ec91d26509493a83fd032e498237ec00b0bde1bf45078a1f275a2c349e28a9a943f169c2cf8bb6941f17bc5908bd50b4e4eb237ec00b0dfa0be4380c46d05c6111c2ef94330c8a328486388ad115e22dc37887690da6212c40292472432055410e46fd801617bc8839433275a22bc58590d515311a9e2d38bd08cdb06d43058059141e3a5458f8dad1de211d42268a1f276e0364a63844705c61b2440487410a6a20cc75683072dbe570425f8257213a1bf438094a500561a9c3364a0f80b217c42368a0f16c236ac8808d8e941f17c45078f21275a2c248808a969e4317c485d882320824eda507cb1d17a23b242d693ac903b427c92387870c9a3eaa19bc6e9165506d619b81b51b6d181e07c937d23b620720dad4632d1606d211ec59f1c2d06d6303833728c6283c242812527665a44b6281af036a3c84b47823d0dfe2fbc4788c2f184a4e3c60e4a0fa8c6181c2ef843d08be3c840678a0e9e4350a421896c528564caca184b9581f64e548db4a338c1a0494aff46078c0e5a2ca31460794660cdca31845f0c0e435c092860b0a5e30b46178b27184a1ba42ee93468c0f117c30390d7024a5b7c2978c2d185e2c9c61086e90bba16c43224a33866e518c519845f024a182c29786e9172a38cc5c58e1b278a388a5cac43d0bbe07ac3228b7f0b3e2e02519c607087a0cdca318139045e049429596df0a5e1ba47908a3301f6525c5ca919f0a3a16640a5549781f61b8c7848fb2946735846b58d6d16aa1f662f89100866f518ca40946329060cdc60b83370fb228ca6e2d0e91ffd28ce5ba8ddf2c7a22bc40295db1ba9240636490c68fb30cdca3187d90906121430786b18d6227ea3ecd3b90c0e049429796df0dd21f642ef8b6b0c8a2de46e28a331bb11ac63068483024a14ac35896df1201525630684832b9a477c9cb93cb117e1154b5a82fb2a11018e0698062943302b40294337a8c65a2c19b41cb890648ec10d8a190ef2072c85f83ff1181524e21d9518a91b1ba41314337a8c60cdc07d9230a913167c5964337a8c6520419b52eda72a4bb2a40c1250c164eccb6281af036a14ac373852f1382241a19bd4632906518c19b81252bf2301c374845f0eae215c488898118f13c862ef845f05c61d5c534885710b220d4a4088052362483c060803700c50cde604845f02720494a448dad16c20cdc0f5c5df0be21914774898103d63c82a44c5df08be08bc171875714d2215c42c8835100a483c01b80d32902018c19bc6e92bf1018e19983370492018aa40c1551095518ea4094631b6d5206a31948115d952162ee85df18595206a31845f290232b4a428e2f2b6251b2a42c5ef1c5e30ac47783511c2d5206a31948529014c1eb6f93072b81521624288f11322217c4478e2f0bba1fe45c3853511a6382c53d800aa903518c24288f113222164a3cc80528f151ee922800aa8f335a47179467185551a66c785ab1b09518e242900b8c1e402c3d8545b9d9631e4a1f8daca8ab36ac9db8c76a84b2f442e58e5e91331da496c889928494e3e1f6938ea8a7177c9fbc4630f9d287e1718a1e91d7118c2ee88c50b3e10fc2f7848d2c1651b442b89110c9a4c3c3c9876111d54f9658692d915e54d6e604867d22694b3e21d8b62a4ff177c93f52998dc6561a74cc5350be21e4c4aa86e92b823a62900c5ef08ba10fc2ee83ef24011a7e2f8845d087e17749e394c312ea3ba432688570d762444520872f0ece1a7a8dbc0fb0dc64a647d943c5a7ee46da17dc3c505f610d295bc44108d60ada81bd09922a140462f291b9241a57ec1b24de188c2249a102c0a1040a37823c5c78b06110e36257874b02f20e327a6c80514913c8e0f7854c8f0b11143c24f199066242c8604d09835634245cb4d41836258821b8c46111de215c42c9097046e127c11a42ff88c217946934149a6564ec40a442b785c61b4415b837105fe4ada53ec5eb259d089e0b2822686eb17ac9f242bd8bd629f215bd35b06ea350418442b185623c6481282b72021058e215816285633d3415882bd1e453d3681b82af1e993cd626f84eb09da3cd2a28c0a50132009a2d4c5a91da1512e0ab91709fef3fdc1ec47b783b6512a089c43d1175018e03187b70225512ea8a8d8aa883084410680af0b7d166e3018f5f0b3550c60508458a84708340568266a83b1ba49a453fd8e12007a787c42b1e1d109e088810f084d4fbeb0986e6a7bf3474a954f598a3a46bc7ac41e588de425c48880d50fd6041c0cb93a12aaa079211dc47b12c608ec9f7814c9aaf425c488861e8d63049411d4685a37a49f40a344a387fa) (q (ReplayFast.packedGroup 6 0x4394109415d88a605742c44db1887e17746d4c59f23751d0e230843f0be617742c4969d17ce431caa18645115e44cc03086d3213e00243a18f54943317742f9846f0b3e15148638dbd27ae497436986cd0ec21d9408484da936712cc013420fa1ba10bc205844d14324f7205cc9b3041e102c2268deb014e32a46d88da924be50d486e8c1708ee02e46f688470fb136a66ea8db9182e35646d8840b089a36cc6ef8dbb1bd21e8486e8da91bd936ee22485dd1ffe243429984911b9e08740b2875a9b734d5c6d8cdd5081611346d88cad24e6305c6d9c59f0be6530445688af212e4bf4a3583611b8536c657085391bd249cc3538805115e3ccc3d08ddf108e37b24c3c7f3046d1d6e2dd94f4841f029c3ad8ca91b9626cc6f58dd50be611841078c17087e0d44246420f9baa06d42ce859f0b56377c6e7820f1b6249146f6475b9bd617744d980a7195217cc4c38dcb1bd2118469392771ab208dca1a810701f6305c3ad8dd50b5627046e7475b88a611842f985dd0c2623ec3ad88ae8fe701843f9821c9a9717cc84b82f7210608dc1b295830346352a6d8c5f31b620ba442b4db180b255c46ac4a1d888e40a4069821d006e28724d9c9b31b6d36a62178da3a5fa211a6a5c037000931fe3668c7e93db1b244cd49b3814e27b44d98b74981b574c5f7cdc127ad26ce8bf8bef26ae305c2ef8ca90be6113497086131b8626cc4574bef96ea261c6548deb0be62fbc6e1836107fa30344568b1a981b11c44438f7097df17748bf92e0979f266410d925321f5287e2ee85db1bad1b160838999036e53343b9858b274a467c362911293db029c4f68dcb16ea287c07c85eb22fe32a42f98deb0b1222bc84f946f23652d9e21d8ae4963725546ea4ae58bb646ea50fcca903be305a4f6cf17130d18f64ed848c8a4f073c28c41b58bba18f2053c1b5014e149c6db95e51b95278eaf987d88a4f06d40538527108a372a293c527014e261a4d9c36107fa4bf46f546a78d4e305a4c3cae10a7237a2353d3b71ab1149e29387a10a4e029c0da802f1b61149e35388450a4d1f663ec8dde8d4f029c29386a716ce36ec2f88db9126a30348808db28d4f37ac5ba85dd0c1e1a9c4f6898711a622bc4d986e3182e424c1fe87d89367169c2f78c1715c24eb46ac49878706278c3ecc77f1fc237b43b48dc28d4f11341158deb16ea01648bb8c170d4e37b42f89101275a354a353cadd0fb22b92293c0a7036a372a1b6c6e702a10b3637782e304c5029e0538845163509068db8fb302570b3498c40a782562bb40958b5f179e04ac718812b014e32b435380592be6062e3bf8fe10ed237ca053c0a702562bb2053c12b16be04ac05381b5143d02a639e836c814f1a9c58d89b32be6003c054840f014e2b24027949e81532c6c23a86a702562fbca26800b0c16090408395f3136614d468d82790a4e261c0c58081015240f47064bef8ff21a9a4c3cbfd185e2fbc60e82e325b2428c4c34d3b9856440470b46a782562bb40958b5f0d4e2f3e0da812b143f1e8470046a78256287c5768b5f210e32b47188b870e32169c71786a718552d7e29c8e28963704ac0da8e00943f04ac50f8aed170e38c48a385f1163617743099479115d2c6e61693ad1ad5287e0da812b126a3802293c60b2536149c294466d915e3cca095c66d0256120c86e8a1e91ab235457e412b8cda5a2c09546338c662552095c12b00b2183c80e4aad8a723baa095c66d143e04ac54b8b1d155a00bc5e78ad6825719b450f802f155a04ac58d853917992c6e0178b5e825719b450f812b05f714e444b412b8cda183450f802f117e477c095908f09062ab4ae6844d0c1e177458d89ed272e0bec469902726a22c6258dc02f03962c6c0178b18955b22fc09584830c1a5734226822b0c5a368c1fe9494953f2a7c7ff8aac979f2f3c5574b1b9636200c41a85350a72369472d8ea908ca4c1a5e7c44716122c5c6e294b296bf2f2c5b0945f16652c6e9db94451b1d2c6629c8c7294432c645569101160d287e988866d8cda579478a46a788da177c6de86450ec21d9437886a68e8f167c62d466d836a19b43a38845290631123a3c66d0e8d20764d08e5e87c757ac1f14747903a3c5225dc46d0b4e177432286f119421d843a08747264e059425d4a0f864e57e246ac5391d19207640e8b3308ea288240ec475103a023c51088d493c711d41fe8699275d23564f18aaf0eea23524f1c4752122423c3058053234208fa4c1c76915e9235623685350cfa191437495c1189d207623a8a2118f108ae2f5923f130608aa3f2c2331b5d19b60da866d23a611b42ef884516561ba4b5786448d4f17c49d685f10bbe184c457909f0c8a112c8638787248e2352336c1b50cda184435382f9001650cc45788050fca2c8497a8a9a8fcb177ca1988af100a427c45887ff103a14e45e78e91163636a4777844b283e4b243c38789019e05943a086c929be4b2c72e87e51a95207650793b71ffe2c6a353c46d0be2177c00586a70c8a184c37788af1796201477594451d851a9e2d3859f152614e45d8461180b2184435386fd9b5214e456c46a78c221a9c37e8bcf28be2a6a37ec6fd16362c347ff90e904651bf6a2f8eec8d4f2c8429c8eee8c2301642f886110d4e1bf49a684a122022d7a37ecd8d0a722b4a353c46d0be2177c3538613275a) (ReplayFast.packedGroup 6 0x99c30988ad115e201484f81b9283e4fb406786c91dbe550491e41b997ce065c5df8ee125c236f40dc8e4e8e1f014c63286c5a016014c078409d9b72029c80580530c1e02747f38cf301e2285c65680fb08d6099c9cf93d6813b029c6dc900b00a633cc04e8ed71b3203c450b840b089a31943628edc813b029c8058053013a33ca078d357001502762f9809d01e22d6c6cd91011b1103c613380f08d8b111c171846b2182240c485890d109620cc2488353205e56d410e40f18be603c45dd8ed922023aca133c60f1b1503c62ef85f30c2622bc402909f1ffe2efc1198eb6813b17cc005935718c6300c5978c671ffe2434447895518a9026e84f884680a7402c04e8db90e6a03c404d90dd086210bc20580e5061e11ac226903d0cfa18fc08393d70b3a578c3738f7100a64cac9c482668c7f053c0a682a9812a1b9a04dc0f1013a36e439a900b0f4249cc33e805908161134301863f0d8a16743878847100a427c3b792fd2592507c9f690ab06c2059406786c90e82147c28e83a70ba64a04953809b05511dbe6d593b716391c3e02c85f3163e1b64408880528b51b162f992b30c2622b491e8b1e8c7f19f423585f3155e1b649598817252a246c50d902a81e3402c798809c81cb0c3c0c2936501ca03c437f8f5f012a083204ec735013a402c31f93571b7211ac3d085170cfa180c2f993d70c262f9c08388ad032e5b7c91e8fb317a617cc33e8613115e201497086c5089a40ac88092c91c9205941b083fd0d711b1676687e518f518fe6dc863f011d145e2f990450a2e208a31fc46b0be618fc362859d10465b7cae081070dd208dc40a88392362404c07d92c30ede4192362d3570c0619f42f9860f27ae184c5f38107115e065c93d96df213e24c42e386c50e1e2d847ff8bca8e1f17cc970870f22024fb46b886d11c851c3e72d8533186118fe23585f30c7e208cb6f8107046e425c45689891d9118fe9ab86030cfa11ac30793d717ce041c0cb927b2dbe24c42e3863f0d8b03ec64292c28c7f2f442f9867d0c2622bc40292e11c8e35dc1198c38869f21fc10e409da01636e4053809d069d139630184e48c2317742c5c5db1d9113962949411098e0e5e0e7851e813b36e423585f30f42180c1cb90b70c7e2f9c9eb8613032e041c45688af0a5648f44028b0d16422a6c04e9445036e2acc2f5858a872f01643d0846b0be61b640868815212e20e44568397256653042ee85351b223a7450591b0869f0d3c27285dd0bb63a6438790b689cb0d3c308860300b211ac2f984e50c7e4f5c3098be7115a22bc0cb8911213e06cc54f85eb21f61b14b098a0d013a132433a44e589ca4aca387d5911d9918fe2f9913109ce145e4f996de89cb11ac2f986d90a72205c5d5904915010e5e02c85f32176208c8229013021a5704171948c813b027454d434f88ee0164235844d09ca177431f85eb21f62f3c1a782291fbe125c1cb92532b82145c41193d68c7f016427285dd08d617cc387882325662f9c3098197115e24c484f8fab1ffe288454a434f80b2181430785eb236a2f3c2eb86670a8e132431f882317ce4f5c0cb8107277e47641a744e588ee0164302844d09ca17ac87d8229092e0e5c929941089cb11ac33e870f10462bdc2728be68e1f0164b6f8879020e274c2ce93d68c7f1324ae0809f0e1e1c2c18b86ab0c7d3eae54492e115a12bde23592b317ce2bdc54c498992aa2f4239ad00b1b72029c4c487349093028442449899312102c187844d1e62125c21880530142025401386e726551d6e2dd875a9e63183c7f3475b8eb602bca51814f1997202c1094989a4e6451c02c840b089a34043d08ac119362fa4a6393b701b20b8c224874110062024419830704ae0e8c1a98361109611942368cca90f3174c43c4735a01636e4053873513121cd49ab87a1168e340c6808be90be233268808ce8931301646dc80a70f423a44b5c8ac11936340c68084490be2532486393ad0dd21b247d58be88e6b451c67f8b470e6a4d5c7908cc922fe340464d8ce901f651144c488030a663cc4644883519ba408466382832dbe1ba49084989881226228bfd35717d11cd667f93571e421cd4664d6b91927124c6814735a6ae2fa45a38c931ffe240c4868835092251142998cd92dbe570408386e923620cd423282810e6a330a649c2fd19d608cc401880d106a243c2998c932dbe570408386e923620cd423282810e6a33228a3ccff0a722b02453c2e3114e3ffa4c3c43d0be6117c3ab91b910b20d4484b8805130e420a895d4351959057647d83e502b93ca62258f28a1cb17742ed8eb6a1ab0b8c9ac50a38bd6266c07c9322a13b3b2c2d58eaca12711ac2f9935aa083031c013503d886210a49798caca04f03eca5194969f67525c6564fab8c0617ac1ba94189ee302b496f45078b76141a5ecd13524fe2f62790c5df0bb62f8a50bc5dd142d3bbe6018d2718cd3a662ee85db1d89324e64990c119bd3a462ee85db19d50dd622a83749cbb1b4422493028def5afc37b432181f60c824a4c5df08d617cc5f393d70c26018408788af213e2522706c8af100a575490749b3902a425c41c88572805141e25f80af2dbe141c090811b1365252686080de82272f8c676894902253716301937290f31814b6f84bf0bae582443c4dbb81f6528a6dcc0b91b6d36cea7a80af02ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x165c153436382ba4d848ac95571e2d0c0ea2a8b1c85ef18344f842939c8e4b64766415d82ba00bc389415d82ba0dbc04e82ef0c1e023c371908d0f560bbc23983952aad07668d6869f05ee215a0aec713005e27cc0ec87130e3205741b7809d06520a4c0178303168e0d8c3098bd3115e11bc84f86451b7a19dc5e88b610892431c3c392470d9a19342a942938e2600bc2af81d902ba2d1c5e9829317422ecc5e8874316c10a4e0ec815d168e2f4c181836f05260272181c5dd0bb62ed2149c5f30c2622b4488909708e6447c4ff833d067649ea0ecc15d03b20a4c389836f013a5ae417c90130be6118421d8a150c4e065428b41d983b25ab4149c71306de027434985f30606077c23089b90bba10fc2c4890525c25a74b648be7115e0f941fc8107032e427c92391b31eaa2a3c5099271275218b4b6c8e611a3e1c1c1494a8f8c9a550c32286770e5e1aec6cb4a13986e1b5424e8bf693731a4c18181df06de027463b92710b16077c63b92e12d3a041c9d4862d0be611845f381971cbe0d849a583e51f6a10ec6d546d5986e31e40ca8c64860707643898303005e3a52181c6930be626e42ee8613115e427c456909725c20764389871906de027423791d70c8a36f43f580d50ebe19dc0cb8199020e0c0c93893a90c5a1b546b78a131c6a112453c8c7f218d0c0e84f880506de31141818d7e937307647494303884a507c18193ec8dab11e414d90be8d271c4c017815d1a062a3c0ec815d118a334a0ecc71303b21b542d380f10f421a4a36ad08f153e1b540ec871306de02744dc85dd25c21e8473049b98bba17cc30988ad1222425c23991d7152a447a36ad08f0e26057436a87a11a051b5654f85dd0e260dbc04e871902ba0ca42f88613115e427c6748c9b1372331c224922908d2431c3228dbd0d9a19dc36a41f7ac2207da0ecd08f160a076438982f90c4e1e842338516960b0dbc04e8713153e2c140ec44258cee427c855872f213e112c9f690ab248e212c32686bb08492c162f985dd0c2622bc456844d160a0d843d083fd2b5a4bf463c4b058be617749708b0522023912582c5dd25c230da0ecca9f0e2605743d08be919d207648804a9f951e423c54f4af78e12570254fcec90bb616b49708e5e952b03544ff80f1020e0cf493d4a8f82ba340240fc5390a662c1236ac6d5103d28862f7836327b6002a1a7c5dd08960d3a50bd461214521e684c9570823321e45de40cd85ea046407480cc941751440a78151023e1b9a4f9c2f90d270574b5c904508de145a2cbc6930b2d274eacc814e9313049cb6f471386de0274047871305f22534411471386de027404787150c1e40743898fd6929b1c54ae049318bd646d433341eb88c607aa47bd42f115d22a626c907890fb182c295426f84de564a43cc55f0efe3f8440ad36d17a51fce22385df04391a9635286ab00551f961a18fe9296d1dbe3ba8b328e6b3a242c9470fa8b62c7a362c4b328a2147434e850882bb0dbc885809d82ba423c04e420f8bba177c59a409d8d8a083c0ae80531b72029c9ab8b4708d6157c17c867d013a2f9a362c20f00a636e40538b470d8a425c4568f330bde157c17c86130bba2ed2362d46b2bee2a3a107c05302ba36e4053820e8c2318242eb44bb99ce3ffc64a420f841e18448e44211915e427c67f8fff1935083e226820f1d22234c457909f0d8a0844238836107fa340497e8be9137233a468184bb24525aec64d46c58f42083e10785a719d2176c6498cfe8423084467685cb1985084679988ad12224754681420f889a34042ee88d3115e222c84f820f04220d841fe92fd19362fa445488f702ca1d049cc8ce88423157c30785c10b4e074c10886c5198606847cf46c5a78a2fa2108c5dd11a622bc84f820f210e326a107cfff19fd0576053805302ba083c5a3855f05f21cd2107cba102bb083c0298db9014e1b1422f815d239250b484b885728ba3ee48e48211253219f20aec6c508be169c2f78e9111a622bc45b880511161f44a2e870f210e1dbc675815d17c51dbe22995db17d62f5c900887d17b91c3e64e86c599a649e48e4420f80a636e4053820f0d8a2e843878b4708be17bc3b7859f17a2177421f88ef24ee2164a398235100a491c3f994888edf06d493f8b348e1f2e84387845f0abe1cd42cf910713f251b44f68a928e6b06d45e8470f88be17bc7488b49168210fc4a646c58d8a421c387867d23911c3e2d385ef1e42234c45b87d108be23bc93f8bea8d8b421c92591c919aa2f7c9e28ccc841f014c6dc80a7041d18d673685331d1d083e1078211041e11ac2f7855f0c6a1b142f785db0b3e44d40da92ce8d8b2ed45d8919b16b118d63078b9f16ae2e8c2ee8fff121a223c4b78612842311aca169097115a215c8e48f330bba49e43ab8d90841f083c59f8b39168a2d2422f919a841f3a4446988af116e427c3e88c9d19a232447ff8cd4837339d4ac68e7a813b06ac5c94053813a014c805844d014e083c65681b9081644ac3d08a1706c6125c76e842f08b633cc63292fd102222bc11a82370c26065c083859d04260534108809501ce18d2133d23d1159083e04e80532016113405381b90816002c3d090dd1dba0d8c217845b19e6083c63292fd102208d411b8197020e508c0bf863e837336e4053900b00a602743628cf30f421c3c23585f3142e) (q (ReplayFast.packedGroup 6 0x273e0208f21139d2b4633e843923752a9e5828bec94df38343094a2d8082273e5828cc0934f01046118bfd16ce2f6a387cbdf2a563332353c23f06aa0f9c4e745a5851a029a258c5a5160511660208c2a84c71bbc1314163acda058c0d78a2d08b1058e23f89a7047e05f425885d502c51a4e3fc86a714de1a4ca268e768d27520438786a714de2c240058c5b1b1e17bc9d685390d263e32537d10b0d4e52045848d8f18b6177c3f68dd48d73540472246a78d4e51345378aa70d7258cc7494aa794de10f488580a72a5658cc4028859132237aa537c6a7289a3114a4086a7289a1c3c88580a7155e183c0c789f108362164402909f095e5152353d481008229bc353800b0bde167c79993ad115e2014a958d688d4f442c053870f29021a9c0058f33115e427c25787008d4f311453794810082002c2f7859f1e6622bc40286a72a564eb46b446a7a902002c79988b70fa222bc4028a6f154e029c21c89910d4d2a9ea40800b1e6622dc3e88aa7083654044f84aa7a902002c79988b70fa201045fe95f108ba540460e4a6fa9022c3c44ccf33115e20140208aa68e1f1c3c53785df1132513488580a708862b4457985f116ae35ec6e393b708da200c29a8911143639925abc5f108c6514c6a9899110ae244429a8a1b1b052bce5798e7a913329bc387948111322d5c00595f316b626846b84b5ba76e200c48892d91c892d5e75c8d930bde403c9d64899a216029c387948115ba2c3c44c8ad295e7364c3f68dd895a31c3ca408b0894df316c387d4810e1e29bc56885f10d7254ac4018805122222bc79994c12216002ca268af3143611b46e54af3a89a5aca568c04113e620144578f330016513474a4a6f8e1e442c053817914de118c5344a6f814e54ac4028859087a26446f649f3aa562bc4a1f8d6c8e1f57cc38789f3289a31124f9c5db290231e42f889f30c2622b4488800b25b230da387c60b2152442c053870f0be2302c61d8a7118351c3e88580a7153e10e4a40848d10b2201442b891115a2002c2ed8a6f25521c3a568c5db0bde167c5374a9f88be118c60d4a6f887244d2526d2d9211234aa4f8c3e7186d261e39b8c78913357cc5868af327e24f923a1c59f20591cde3b48c368e030bec58e46b9a216029a08fc0cd0c7e047c34fc6e7268a009a1b1cc79186e08460d58898830b11ac5f381a527ae043c3a18ca080830dbc0ae8363014e0844020927317d101060c2804106de0d8c108805302ba2d5c62d8c771b6231120c2c04106de0d8c02985ef0abe02e434f8185281e167c7c689f91d911a7e5a49279149a42da0c2c36f06c602e402980410bde184c95988b715fa1f443ab8ad6808308441b7836300a6157c0ae840b00821a7c2ce89f30b4a167c0c294f51d351a7e020836f02ba1c041b180b908d60844029855f0c1e2f9c0cb81ab0d7206144678c3680830dbc0ae870104220d8c029869f00811c06a9f867c8d3f157c93989f280830dbc0ae840b06c602e4235821100a6157c30793d725662f9c0838aaf032e061485a88dd15b601042df45178eae4fa4a49421186de0d8c029855f014e02e434f96b7286622dc3e88c9b0eae334c1b7836300a6157c053869f2d6e50cc45788050bbe326c39b81650a2e0574307844d08161ae4108836108e2537c99e96972d7e545c1ed421186de0d8c029855f014e1a7cb5b9433115a244410b85ef23aa340c3d082111a011a7e28b85df06de0d8c02985ef0abe02e40ae81db08d61a7c380859d0b4a167c7648a451d36261c7c6840b1b651c0634f836f06c602e423585170bbe014c2af815d0c1e50cc5f388af116e065c40287d10e6e1d5c0b286b90e024c0474a4701a86622dc3e887570e023a4a34fc36f06c602e4029855f0d3e18b410b90931afd1a7e10b836f06c6014c2af862d0d3e22bc40280b908d6177c5f381970a2e057430786b902ca4b246d547438ec22a7a35cc40b2881145e1b7836300a617bc2af80a70a2e5adc5ad8bce8a2f177c1b7836300a6157c05380b902ba11ac28b836108021d0c4f8940f28662f9c45788b7032e20143e887370eae059457e844d0d7127c6537952c8e87177c5eb451788d6177c2af8ad113e2145ca078be703562bd228bc55f0a2e1d0a4f8c55f13e11d0e2ef82170e864aca28bc5df0abe4acc3d0851697af157c31692b315ad2f3e1b78363014e326a4f8cbcf13e22bd25e7c5df0abe183c0d58be713e249aa568c46b0abe18b49598be703562b425add3ad15812d5e0c2937c95b70854106859d15b52d262ee85db1b212d162d5853319cd1fc6634931718a5092e2ef89ef08c2352c12582c682f727bc2ef84610be657c4534885710b2425c4029083046e40a4030815301b6034c0bd81150fc61fc259fc5f30c2622b484b8be70fd6119c7244b39ab5a35da108c67d0422184a582c5f108c62f6254fc5f30c2622bc4568be727ae491c4258061263d2a562f98613116e1f44ab843518be60d44ab84a8f8c06211c29584bf1cdd2856b598f731d29284eab88d5710ad27fe3f5800501a927ce3a38c6493e34edc4018539212e3b5c4dcd46b1cb518b63168d988e873e3400589ef0e8d1c4e60389ef1afd1a7ea198f3318011a4e3d08ec28c5b167c6c74627a75a31da2cbd10b19350d8e0ae83630816402a2a9c1ab1585145e80796b70b3e56ac7224395a206) (ReplayFast.packedGroup 6 0x5ee0bd84610be610f42ef91bb14d21234125817502ce215c42c9097049a20148418237000a483a0bdc46114d205e458640db8be610f45788aeb1176036c0bd859f0b560872212c693000e2b021dac3b516b61094b0085530a7230122a9c5f308765b5430496010a724f8c60a4425980e2d6c1da957110b2201421285dd28a910965ad800718f217cc21d8461226a55c442b9097210624445208a130ad2002a1dac007155d054e1bd901081b717cc2ef8613092622b484b87eb115e20142ef84470fe640a406d815306b3425c237824d13fd0b1e0208e28830b1a4c64d40638eae32a2003c007030a018cb508e71058e5b7c73242c7899a5aca031c185000e0d6429f85ab0b3e018c02082c72a562014b008a8f1d010b1e1da8df6830b001c29f85f324961c3c0208613115e20140c28df9187e35ec19280cf0b9e348413c82592029061600383590a7e17cc9258613115e2014456891100823114a958d5d0fe6111c0b481851b720b8c23596012472380c9b38ca1058e10920c2c041000e14fc2f9924b0c2622bc40288ad0d2606149ed8e048a7f1a4c6694359800e0d46349835106b23e3473a96df0a6639921acc3510b56167c1ac853f1cfe5b7c734453f808214fc406890f1d025b7c6bc90c10c6914fe89d952b076b5b7c6fd4359987a5b7c6204351a496334c73b85f30c2622bc4028041188a54ac7004113a12e2444062cac70fd5018e622800780c6044c00380c5035a08f66c78219ac6636aa0d6c0411ad103160038219035a0ed411e80c51baa092e125843d0bbe11842f987571a3a215c534821f212e2444126817502ce034c84182370f2215a408887f72251092e944824a818b10f42ef813903b603144018857043e25ac06785cf1a6d031621e84610be6425c48890830f2215a423085f3212e08dc84183290e320312125c43d1a56092c42b423d876a58047654219800e010470b804106a238ba0d6c4610be649fa08ac3e70aa5031648880610f261e4433b811510960314163835910d9045617282e70fd1001e603867d18b611640038903095e31da003c5f30432184c2d58719027214fc44087f51e66116421d846103b6425c8418237032e018400382e3018a58043f840c5858e212c1ab81ac800f018438c81390a7e220446c87e30876076c0038115047a0314163861c847b24449b38c1718ee1d2c52786d484332bcc22c411380c617cc38781390226086411e88fb076a277449f8d9327b6354c1b88d90927f10f42ef8461134e200c42b821f127e033c2e78d06934f11842f990971222420c52087930ad21ba493d8d8891f7018c089843d0bbe55c442c88052baa087a1dac46102f229a2003c0610a7e22043f187f5000d08f610c8041047a35842cf85ab1ac65b7c6af423d8432010447d83b51c2a14cc70396df047a38421dac13903b616ac2cf843d0bbe11842f99571043a215c42c82e3212e20d44029083046e0184304852f0dd20ccc1248a1d076a1f4a47dc43d0be6076c02088fb1c36385445d817a91f717cc10c843d08c204e4020859f0b5623ec10e8a6911763a7cb6f8e2291f716ac2cf80411c125b7c70e421d887a177c23085f32ae2215c42c8a69212e20140b48177210608dc10f800514065b7c5034219887a177c23085f311f62f9c30983e5032e22bc40292230439044e0318113043230042cf85ab18065b7c5ff421980c6086462c957110b2427c7ff8c5c8433044c10c843908c2176c2cf85ab091a216484f84af18ea3144b6f8eee84330104611859f0b563094b6f8c2082271a4c56889a680c71a4c020806302265804537843d145a340c2f88463043232544e78ca30eae0b8c42b885914d2212c488882f06ee1e4c8f88a26939f541430196b68433118c2f8952b0b3e200c48887930dd249ec67941138d2658045e789ce80c704e43498a01160a10e45a28a6f0226182429786e9154e3254651875705c6117c42b885914d220d410c817502ce018a089c9c314d205e4673811319452d163498b0527b629bc5ab8b4519b25b7cb5b4b578d2654ac2cf85ab100a21648b484631bba5b7c6704a6f97c6167c2d58a6e960b0104516ccb50b3e16ac65b96df196528063498a2d14022d6c5b39433154e339c67185332dbe3362553c1792c6629a422f8caa94df2f84b6f8be494031a4c9ed8f21154e28045828cec945b3c840208cbb191e28b49ed8db908be349c65f4a01aa562014457963b1a051c3e38796011402492c2ce869319a617cc30988af100a427c5378b572a5639d46bd8fff1cf12d5e2ce85f30c2622bc84f80411bfe35747ff8e0294df3114500c59d14022b445374af3915e427c63b84af18b529be3878a012c021a4c790859d16b62d9ca19861315e629bc64d4af399ce338c29985bb19b129bea95880510b234ac3ab8a6f198e58546544a6f94423292500c59d120217cc537859d15e62406349804119791c3e2ce869300822d5c9258cd70c2622b44578911100a48e40c2870f26ce1ba462284432a560c9406796410a3e240473c41859222425c9258139008232c46fc8c1f1aba28049b380d50fd61fcc81484470dd2054c0bb800524f60b8c6fd82c703092d5e2ce8b5715a22f3e3498f2116b6340ca1b8b67915e2014a958ce896b71a4c5f44b578b3a1a4c4e785f315e629be2ef8a6e95e701046118b6717f9))) (q (ReplayFast.packedGroup 6 0x12dc08d86c5004d123e2f9867d18ee3b249d5952a884b17cc33e8425091e12663099633115e4644761448f888231cc15c8c371ffe119c1aa890310960b8c22dd3db182d109663b8ec91dba5a4c72f43858be638bc71487c91ffd0dce65e8ce919e62fa41838d0086c72f8453f8cde860f05e43a142b998b60d8c632424ba35e49f49628f3483b311bc9eb856925dd06d622082590495064e0c787aa821717c415c40c58b3e3b0a004c3f30709001e0858193000e17ac34980c5060e07640048193036907660858193000e17ac349915903b20c1e30887052b020dca0ecd159115a224c84b810b0012064c00385eb001617bc18386090c22580438285290a86041c25b823708b626543af8f8d0add042e08580091afd042e0ec80410d26064c0048cd7018a042c66992790c2628548a58e93120629e2174c09b095d076634981930012031408581b580163ccc73b410b95fa1c6466b88ad115e425c4888e9519a61b6406a87eb288e4d9c08381090dd219dc09f9279109a15ac085413f8d7e1bd441588e2821749ec00540c58012064c46a4009827e1a4c0da8009193617cc0d6843908c219bc42b8859212e427c11b8107008214e4b008d671b4e12bc6c64009836a04fc0c986930012326c2f98461169203146d68613102e18b48249468818b17cc5a486130082075cb6a8461046e041c246885710b2244484f810b018a09340ec8499095e364a0ecc0411ac236e479981d8818b36bc6ad80c503b3400c005410b8be601040eb85392daa1bf46d3810b13c21262085c0410a72359a004c1b5027e1a4c0ed8041115a22bc45b90971222427c3e88c9b0be6118484195f7046e042c0eb8b4903b21e1c8d9864d1b5a0ba48998a4100122602174d3d307ca425ca358d751b5a56b46ac41d9916e1f44456804103ae36bc6ad93d322660f9459c41b5827e064c56b413f860e17cc230957110ae425c11b8107027e183cb0087b0827f0c1c0c981db008204fc17485f308c255c442b9097046e041c841885f111e06d421d96d5084a157c0ec84ac884b002c4f2900e85d310942f990e31206243444782e90b1104fe0208193060e123c09f85f308c255c442b9097046e041c42f888f122210ecb6a84ad19fa2602256c4ad2dbe4272256c53929823b1c8018dd8827f04fc00542c19b9e24ac754413faae2217c4478f3310ae425ca3585f308c208dc0839083032e2174413891108765b542568a411302385c6ea8e450ebe1ba409f93a121b634dc140825907e60b02256cf331d95123e0c98b1c85d35b041748b1e884b10eca078ae516110766230946d0da610ecab88857049a16142f98539212e08dc085908312225b54520898103b2002639780088847459c79943078326001c2f586930082183c78a861122b21c14183800b031e0dce2a3951109c90c1e6748f33115e427c65e84af1a010ae62318fb484970fa41c341938292001a0a9c74b095e458c2ae4149ad2a10b49be817d2cda03e499581490fbe428a031c0411ffe1e1c25d874b1975001e0a980630d260104003824b00822bf48a58e93298e1c4a003c15300c6001c0c985f3024e177c083804106e60ae48a583071d26371c3c3846b299d0d4674b8e7b2c663812183d52b2c66200c6e690972a790ae62f98df91c0636e4794953c849732c4666963319a9064e031853e830b12b408f417b832608320a9c0631889036e0568407095a0a44505889d0e221092031c1530496036c4f7806315ad054e06d85f3000e041c2308237212e46e206dc06304961a4c06d817b1569036e031869301b6092c21e85df0082054c31e40db830a018c12585df0d26010406d815390b220149d18a9d1579036e06d869300c6092c003810700820ae4695896b02a60c1c9048cc70ef228842e7430788c62b146468d2d0a6a2fe467041538bbe054a15cc43d0bbe2ae406c93a32be2534c2478809084611744198307195e14d415c8cb317f232020a9c7cf1581036e34980630496036c56040638496001c03185f3020e118411b909710ae56a2031c24b0d260d4464d86931202054c42c806282a710f44028553210a54ac6518ceb08be054c2c245cf9a56177c2e788af0c265adc68081952c66330a2e7c41b0aa7201485c952b19d510963bb8976876b1d7c87a4351824e001a125c007020e2d6c2f98461046e425c42b9571180d01869b386e9128d001e03080071afd087648a8811115e031430940078d260184125960119ae08742ef800719a60d449d193ad1006201429a909712222a3c00580c51d290d46003806115f9092e0308350843b3114030c3b500c227bc3498041043a58041258c9f08c627bc0208c8f14d205e464a424b93de177c3e794d328a6270c6968cc10e124e841f98c8c843b1a4c06d417b93de326a06dc9ef2441018621283b5000e0104030817b01b62b3a0bdd601087a177c020817b2c022bc423091bb091a215c84b8911247a420c52086030ad22c3a030c00700c2010456783b5084a036e2308a6902f22b4a030c1db000e0ed421280db043a182423085f3087a177c8dd8a69091a05d40b3885710b214bc84b8805210608dc907806101a61e5c1268fe1000a00342b48a712c9d08760208aeb05fe2bba06dc04101b62b645678ad50be610f445d84610bbe29a4246817502ce215c42c83591e4d036e0ed804101b6) (q (ReplayFast.packedGroup 6 0x47ba128c29b04a10b963f293708583119486a42618bc65692125cf870f6d08ae8db82788433208ca7341ad88a245ea0d1c451045505de0908dc481cf36e46da40e385fa001a070c1db02b902761b7809c80a70dbc02940a982c202a205cc36f0171018e07382f0802b481400a405b88660f3a001c0e300060382003c05b1b1e001c02d806302d217cc0d68dab095e240c4868423111e1e846cc94c11b5a3dcca34416980b636940b4805b0a722b5a0b4c2e500b606b410c805b180d03b6130917a800b17cc9a68f290896176c1a7932f10fe03543f5816902ee0014a0f40c38886092a031c6931936016e00382c10f42001c061806303460c0c22881db1d923b2c2ee85350bd659b487d80ed1d3608a40be8a0d0fbe016c2618e511baa043495992ef097a3f521b1c5391c290c0e061869319d1018e0618063000e1a4c67481a305821e84089c5f318b64edc9d68803100a3b2c089884700150b0606181a3042314e476141a380c62c24061c00705820f2c10881a308a216ec2f5966d21f608a4076817d0fbe3d7c22d8a0d080a131406192e30f42180c39a41a384220f2c1608007071a068c18184af1206243424893b716b63dcc815430380c60b041e58211000e1a4c680830310061e847b98ef08347176c00386930082068c1b18c2b2746200c3d08f731c610d8e5ed8f67298d08461e58063000e1a4c020800b08b20d8c1088423089232f45048a190715084668087a12c3208421b1c00708b2018c005804106c62c7222cc0630016226424784230bde167c9d68458891f002c2f7859f0c4d0f2e16085db00c6001c02083cb08a2123c24c85391c5217acb3690fb084608a4076800b02ca05f477f83e5080a248c72d449980c62c5c24784ad058201040038063079612642dd84510bd659b487d8229019e03b40be90c5004e3d7c9828acc895b01040318aec8933002c1b1c36315d9123e775853900c62c721b1c3630e85116eb3690fb01da3bfa1e5c38d0796116cb198aac88b72c641c643cb80822d7a1c6c04100c62bb45738aae85cf010457642c1800e1a4c02082e7071a0f2c38c8cdd1c163aac25789030f42425c75695f705810f2e29c8ea8871b14d4173438b8f4238c21c3c2590d2e3f121b1c16524990b9e0318b0300c6001c173869300820d8c5608aed279a114458e90e3120624442f5966d21f603b43d08229163e05940be94471a2a1d0c506875f0a862c3c264859a86c7018c2998b1685cf010417385ab05710b9e02082b90a6a018c3498041155e111c5608aed0497176c0bc81a680c7001c9ab800700c6167402082e7049602bc4cb815106c6103c8de8e172cde34da125c00700c60b9c2ce80410496103c1c2c0ad272a5a3c10acccb0429092e74d8e170b3a092c69b825909be13b447f8fbf12ae3bf2173c00700c6167434980410b56167c15c80af132e0544083836307ca101420791bd05ce59bc5fb8d1f0d3635321b1c0af199653d2173cc2b197a38bc70f85f31e521d6c11b840508ce37ca15cc1b51c15098621684ba836b4a4462741a3808238ba0a9d1450719018e0a980070f42001c9ab81a3000e054c15c869300c6103c05681b508ee125c215936908921774173836318b639140d3846704c10d8e257890d09220544a9580cf18e6229c22d42e799fe1d6c2998362836b068c2ee869300820b9a031c0410d260ae400381a3070a177403185f30932177463981b50a6610140df93bb189d018e22485dd19fe2fa48a2806319d21b440bc89090e96210c1c5878a870b1774173c3851979068e0d182e5a6ae001a0d1c6930082068c717426182ca2b6a0d1c48f1a01054e0039357000e0ae433e8153081e0f2c0d181bf08e24cf4215843707ba1d7c2b584ac834f17cc47b861283470f2c2f98153015a001c207867d095a123c0d186132c662cfc4578197100a257c10641a3879612b424781530cfa5a3c08384410eba1e1c48488431206425c61b855d131631e423383550ece1d8c686884b034e068c1d982e505ce09841c344ad895a0f2e0a98693008232f43498be91a0233a4257890d09220f2c9ca41538cfa001c04782b90d2614fc20281bf08e2497c8fb93bb085610dc21683dd0ebe054c2a9856b891e17cc2ae86132c6622b44438eca8abb1d7463c8eaf0f0d154e349808f000e14fc23882b9037e10148fb93bb24be10b425681538cfa01043ac8cbd06c634040208be919d245143a5817902a609e426793932536407a29fc0070d2614fc2a9848f0cfa15742f981b50c2658cc4578e451baa42cc765455d88e611042f981b50c2658cc4568e45073a3b2a0dac4410eba30dc5fb81b521e21e1a2a9c6930a7e12b633e84ac8a7f01045f48cbd088e3404644825921860e361c68ce88977049c96e42119de2084472f44259a06475467942b9800e4d5c0038693008219f421283730be612b424782b90c2658cc45688af1d6a425c85c946b1c8a10147e842b98be6316c2578903212e244415c840508e2497c3d0842b18f2235c2378791020e1d7c6a0863e85730ae43c6902a895b17cc0208e2f1856112430988af100a427c10f8789019e1b2497696ce884b19f4349804106e617cc1c2848f0932010434983730cfa0e142478007084a10146398c5b18ca14cc7ff8743189e240c0b280af112608340cb81bb03621e0493a8f711382) (ReplayFast.packedGroup 6 0x16409e814108ae3e9c30787b100b7120438390ef00b648220a0c25101ee060c02c800b0846316c0a08345027a094407b818300b2002c21189ef222233a20a0c25101ee060c02c8347001504f60c183ab00320d1412880f703060164005842305fa0d1c6ea806b8bde11142ee845f11de14e442b885910be4c6cb059135100a1d243a2874714d2087c126817502ce0dec0688141027a1f4c17586d711a220f43da87b310a212e4145856300d50eae1a2825101ee060c02c800b084637548b98b08868f108c584434584a2037407b818300b2002c2118e7684a3060c5e880f700b2002c163825105ce44446f542e78872264442f888f1e663b22128c2c7087203dc02c800b0bde2c7468081151cbe11f4b6a8deb13de31dc7d385391dd61c54aca825121dd0b1e06e8e9283070d1c00382c7030650ec5ba418381ba2e842ee845f03050b1e1a385dd000e03745d08b4708c2060e76d960a822309544fd40dd81ba4f6c08880dd2222060c088c11105ce14e408887a1058d0bee17d8b1c8223044488580dc822304440c1c29501b904460c185390306044406e834500160bec4a6881e868b2c742ee88d3135e2b5a0c1c11101ba1e8458b8183001633fc2f992092c2a1d7c1e08e5a83071e840c18e9911a5060e3d08cff033a169c2f780dd115a22c40c190970ffe26344a98d48841f14e45e54111868a0444107434581ba001c14ac2ef089e11dcb5192090e2a0d148a98295224e420212fccad000d037606e81db013a097c9ab83ab014e30ac7178cbd1c2e17cc88043ab8756121c06e825f26ae15ce2e68c5a87570374243825f108a244c40288af1006425cb1984450bba076c3078573049645dc1d58ce88ae705b40d38ce8890f037412f8573108a244c40288af1a0217cc4aa8ec884bf097c06e81db013a1e841bbcb5f15d9097e06e87a10e02097c29c82fb8b9a2c2212fc5cd1d85037612f884505f614e406e4307aa562eca06ec0dd152d0bee10780dd84be037400c825f014e03dca26800b05f637ac60b83071ba90bee12f87a101ba53f4ab688a105f614e407b94fd159a42bc57a42fb9cb642bc6a4425f81ba0ddc9ab80590016097c04e87a105f6121c29c86bc8dab2cec2118b408d7b4d5c54b4487897a2e121bbc2fb04be02745c3835796660c26b198bb285f72f4412fc0dd210e037412f82fb01ee01640058db90846375217dc2fb04be03dc06e805900161e8491085dd0a72031495942fb84be0bec07b8aae85f703dc17d8ac101ee037402c80f7126e503c4a442fb81ee1e8458b425f85f603dc58e40dd81ba211412f80070221097e003820f8f422f2a06ec7a101ba001c9ab8bcb022314e454b40dd800e044406e8b748223001c5a340dd800e01045c3800700820d1c9968b6108d617cc10782e3179614e43688fff114e1e14481890b121a2044425824d1066124411b83570612043c088825f06ee1ecc68780dc875717cc2358613046e08d42ce8f7710450d1e0038bd0844b2ae457785dd2391060e4569097137103f634483de803308940be83ab0306006407e4225a00e0d1c2178457044a121c11441838c16060c0be83ab064e1af2369c98718c91b1665395ba8d374e8ca958d928c7b2014192463593062c7a316c06f03a1189e09390028c3b10ac64142f185e23a522e7c70927fa049c839452da7fa049c384852d132e22ca2ddc3f508be24122b7d68b0add1076067841c8adf21142b74589824608ea2b7d21b0a7f14fc2b785890b76173c9ab85a70bde177430988ad212e038470080e122a232f22e7c53f0ade17bc2dd80e11a7516ee29f856f0b57038471745898b4a15be2c485eb01f215bc22285dd0a7e169c2f78613115e427ca3787888b1316243d085ab0a7e4b4c2ae45ab8b121e842b785dd0a7e169c2f78613116e1f449698589188a48043248c3708be0f5c60b45898ade111429f85dd0b4e17bc30988af213e1e24364899b0ade177429f85a70bde184c456909725a616245f4802918f11626422856f0bba14fc2d385ef0c2622dc3e892d31e220a342c28c49153e19222c2d0a5187d15be2c287a11d2614fc2c285890c0e15ba2c4c5850a7e16249698beb13d21e8462345899466161629f92d31e2a15ce9ab8c768adf27a4680456b93d233a22aecbe913d231122a9c46301ee05744cd86c928da2e2229fc0f702ba2e1c07b8bd10a0f108c5d944df96f22c949568b76848303ec3718241250513162cf8492897b108c5d844bb887222ea256c0f7168d128e04e80a716750ae615c8506891f36e46ec96331bdd116e7b9880281ef03dc6dd80068797110c4578861116d0ae600983ca81ef001c247933908b6123c07b821701c604e425185f31b9e28e475583711cd611dc86e82b91d35128e22d848f2d16337222dc48f000e116c3d0847721ba443435b84ad1c52128c68d44ad8a6603dc247845b000e11dc88687a10d6e126444b8d4d09471a5c7ec4499ac663b0a22dc45b22b1123e047845ba92e001a1c6c40b25d506be141838c81ef001c81380f6823b22fc8ef811d035e035c9ca43cf882253aa1c6c35507d20e3207bc00722b2113c07b8c7322b2001c22783cf01ef208407b8225119a051c0be845980c64ec21e7c00701f6528c2998c4e87971524697438d88ce34221c5c44d09450d3e2fa8572860712143ce42f18abe)))) (q (q (ReplayFast.packedGroup 6 0x14e05c81090cfa17cc23595f72566204440b88051236014c0ef8225050a19f495982378abe0be2112c67d256657dc408880503be205c48d85f308d61e4c378810d25de19dc84f8007195a1d842b0884d1d921d1c522941f21564fb4068c0d10c9a136a0efc02f18be4edc6c98059201d014e402846b0be6167c0298cad0016001c0ec859f195a001c01789f324ad02e608480b91b722b745719633154102e6084805b08de02e400381de817319f405c8cac8213010c112823706560a2c6ea8db90e32042400582e9067f17cc5bb826792aa180c133432b8086089411b846f0bd617ccafb881712361e4c374828b06560cfc00583c18c0659942724379ab822e9a19fc55f1d92177417c92b286570a2cafb88171236425c456846f0be63ccca60828583b2002a11bc02f046e36e46f78dd908461734656800716f108de01795f7212e22b41458ecb0be600bc82294c0844b010c11b828b044a36e456e8a8b0e762b8a112c46f2d76077e0ef8b0f08de42dc85d8c0c83bf001c02090b72d9208940ef8a92846f00bc5868b210516027454d85cd15e1077e2118a9883b3286c41141b7805e177c2ed8c5e836736e460b83ab1ba902e623595ab0be62bd49348251155e2f9c6de8aed032e1d7c0db927f15f9010e0218cff0a7202e209fc4391321043e0178d0281732b04021c0430172014c087813f2bee425c4568f331d8504fe58b810f808614e402082fd00a602e40ae85f3027e4cbc37789151236239c40b888f032e06a406a8f33021e24bc85b8b0b09260a2406f859d15f62374554413f8172014c0ae802f12822c342cf8b2112920a2c5594043808606cc6f4410988de17cc2ed859f0a8a36f49eb864524ba1d94084813e82d336e45b48dcd0b9a371a062cdb91832108c6074043808605a4ac88e99008605a495995f7102e246cac89097115a11ac2f980c5175607640ef895514363aca0efca1b1775076679985a71761031600380c5195905a6021802f036605a42ed8ec682d34acc0178ec7150205a42cf8cac836714e402141ab805e4112021cae115da016c02190b7162e17cc235932f1236205c11b84930b3a041c6568007161e26ec273404380b606ac58b80038bba475c211844508d617cc99786ef1cba124c48a89171236244447395ed0a6615a42b38563213e491c0d481a503b21b3c3658721109e1e1c087850f107e1d1406f87db0fc21f0c434887b000612ac340832b050a1f4c000837b06f2010a0d5c02f0366246c4478f331615016e58f802f80b600bc1f5412388be17bc790843f2d6e44d206ec041195a17bc0ae8af503562f9c56184b107da47d4566405b8246016ca1d80a680b7048c65e85f309720fac02d853f0246037421f81df03c2387cac08df283bf03dc20d40dd824638ba02dc123197a12e40ef805b07d6048c06e85f308c20cfc0058cad032a23c44b696032d510cfe2308123067e27bc1e084a308c235ac5c490372be10f0623081230782128e2ee96c9170d0f061f581231f8630b219fca8d067e2bba0efc05b07d6048c06e8db90972077c47883c11322215c42f9097111e57dc65f84a30bba14d4469947b1965077e0918db90972117c02d8cad0bde089484381df290a162c7ad89b5094508961128a8c80b7048c25c805b0aba32f202dc607000e0fac02c845700b63e9a303c1231b7212e41458aed197a162e4fc858a8b771c54240920283bf2e2465f81df1859162e57789ef1859157657689ef185512e606e81231c01121e2f980f70272117c4a78b8517121774693946d06e21b244cd8b268837048c5c343eb81ba45621e0c12315d90eae2cf80c286af58cc5a04347800e2a242e68ad2868b03fc4a142f795fe2a442e68afa80330064003428ba10e001a128cb0902824a3a0c1cba1188a39dc003952b195a0506402866c827b056c0c8412382460504303813d0246060c0a082510b9a2c2429a8a7b1d3509460a0813d030617342ee81230c0e002c46988b70fa20a2c1fa841a828304f40c185cd0246037430782510516050417b846108ba276c8ca8cc685ef1774163c9ed131d050609e812303061734128828b06de03743078141232a544c3d8414183b605040ed8dd52d7227e485d4251827a060c2e684450bba048c14583f504a24f6c1fa800b1252234a128c5dd13b64f1c24586c910be223c469899b0015060e0c18d01058e04f406e8e9308720fd40c18d0104a2117c245885b0ffe477c9dc8ec9032e397c2d683ea84a30944163d43b1bd5094606e8e931dba169c2f7845f0b163ed20c1c13d01ba3a4c21c860f0be627a40f08edd031e397a0a0c0dd0c1e063c0a0412381ba183c09182f703060bdc9ed813d04a20b1c2e685dd13b604ec62d42f7824604f412882c707ea17342ee805905d7363c62d94d31611048e09e8251058e0374175812318ca077cb458cf282470fd42ee85ef0a7e169c96992010aba234c2dd8c73186e22dc60b89f70fa2048c603945d17522fda175c13d04a20b1c2ee80dd0c1e002c2f785a725a648042ae88d30b762abc61b91df1162305c29c81970ffe0bdc639853512a61dc43bb81cf189e51d45fb42c78b9a0a2e06e8e7684a304f406e860f058e19f463b92d302763b7422f845d1bd6465472f418389061ac20a0cfe50b8e49143d8413d8306421c09e835704a104f60c180dd01ee) (q (ReplayFast.packedGroup 6 0x29c05c811302462cac3748981122a427c2578b99255a2cb2091c003014e027405c8113150e58cc5494113813a02e4021846d0006029c54c8b2b0dd2260448a8805021f0c1c59a40b98006029c07b800704a232b204ec09d0272000c05c81a3021e002a05cc09d0272010c23685f10006029c00c80b90bba1114089800b0246264442b912d0a6a24443a58a1b174d048e2f88b99095e572448189450969044e001810f814e02e42118019176502e6001801917a1027600190d700322a5a021c003014e014c021806b8b9a0c0202dd0eb115d014e0178ef0808703140218003000e2284227802f1a9e497c7308969215d010e07b8007195a038c00180a700a6010c05c806b00b5014e017804317a6000c053800701ee014c21c845f195a17bc02c802f036e403c89a4053800e000c02988a12be600bc6a8800312d242bc731405b81ee016a04dc1412a55010e00180a7008600bc1458bb7084612bc5e0890f03461f445d28757210e2d92021c003005e1fe45ea4003800632a4087809b0be2000c02180f7013a044c091821d196a44045ed421d8b9a33a2091d357024632d465885ad087e06ce4f690c682474d5c2ee846d0b9a0b1c6664113821e026c001804301ee02740898beb197e17c44898805115e25546754113821e026c001804301ee027465f935708da17c47488cd5037233aa087c04301ee000c5a3409b821e000e02180030136044c2ee846f02465b246dc85cd088a37444238805213e4b943c489ed181d048e07b812303662c92091c0f726ae2da41448b7301ee14fc5b78db9108e41845b641138136000c6dc81230226010c001809b0246287c23785f3183236e49ab8dcd0372375a091c0030246010a0d9cdb901ee2db41d580c32a562dbc22d8b6a824703dc5ba409b800636e402180f7005e2de4002cdef0b9a3762001c04301ee027409181b3000600142f991011c2e17748eb891302da2014a9b88471b3900162f980f7013a001429f809b16fe2e049a68f290c3d001607b809d0272026c5c28b7f129e001204dc0f70611000e0d98123008603dc04e8003043a17748eb85f3013615cc61182671849026e2ee846b26ae266cb5d86c9013623c486387890b5a51246fc409b8bba475c22285cd131e1e2404d8e70843b048c0d98043000603dc04e82250bba08746148285184508762ee91d726ae087421f8dff050a37e2112c5cd088a17748eb821d18b5000e07b809d000614fc11280f7013a2c9c9ab855316f5089607b8445044a177407b935713361b243c4909f2892211c5cd4003800603dc593848726ae2dea001c0f7088a000c10e8225965a0ba4597421d8bba03dc9ab899b0d921e2484f9449108e0872001c0f70272000c25e41b38246010c07b809d036608942f99101060300bc765422581ee00bc5c59633176d06ce091846b008603dc04e81b3005e089461785cd18bd08969ab899b0d9208942ee802f26363812112c5dd005e17344c78e7a8367177423580f7005e2cdc9ab899b174a1b2498d41238086048c11281b3060203dc04e832b01ee14fc2f9833f1c42099c70c433f8bbe110c489816d034e20144239106865714fc07b833e8603177c07b809d06020cfc1958847100a4b9470c82851c550cfe5df8bb5171258dc423432b8bbe0d341958e11050a3872195c5df0886244c0d388030b5a24449b58eb28603177c07b91c906022e142628b7e8603177c8e480f707562eca0d9c225008603dc04e802f036638cc76685ad018508960918043044a0c0407b853f166a17cc62e826718cd0c06112812300860c0462e867d050a31d2180c0f71669089609181d7805e31e20dcc4392065048e2f9846b0246010c0dc80f7013a089418081d7005e5aec301923d10ae1d5c9058d6a83af010c29f80f7013a5aec0eb8eb721ca40cc710430181ee06e4112853f177e5aec3018b63247a28ea112c53f26ae089474185f30c0639e491e830083734d5c2f980f7013a06e4195833f06ae0dcc71580f7013a128448d888f12aa38621b9c46b0be610e41fa8ee91b825aa21abc3571c2238742ed828486af17cc21c83f5117624a44aa8eb2867f17cc07b8bcd0976121a195d357044a3a3c73c9279050b16b4249421d8c1e39fc738896f043908969ab80f7174506e607b81b9044a475c4f4819d0bb6239c3778e14844b03dc1128439171108962f988bb1762176c6d441b98abe00bc307896f044a475cb4485db102e246c0dc4225973e2e6410ec5db0925048e02180f7013a00bc09181b31c6617cc017920b10be223c4aa8ecc836703dc0178bd482474d5c029c02f1d2d010e0298ca900a6010c091809d043a2fa40d985f119920d5c59d41b3805e2d2c66085cd19d9048e0218053043a001c65680590245034623685ef11de4c3c93f88eb10b21d843b28561255a4f0437880d08247001c674837302462fa46698f33071a22ba021c1b308da0a2c10e85eb050a002c2ee805300865ae41124285843a014c145809d0daa33a42e68cbc844b191437483c0843b014c68041b380a6043a089c91325a620144238dde81a3427c402844b283e42ac9f6924701a104262f9821c818b00bc5e940b9805e3a52029c02f021202e402980c50366044c6a941b3836632b2062c1df1b720314656800b000e0cfc2e69633164903166dc83ab0189077e017848f1835) (ReplayFast.packedGroup 6 0xbc489869b153502e604d8bb680c3000cb06800680a7010c0178c3b01363922021c06100a6010c07080030172169c2d685b11c22044e4c48e06817301849ab804301c2014c84388f1026202e408985f108c644d2089d08701720184029804301c2435c08941318bb6177470c4113805e330487f8ae51c3502e6030935700a6010c0708e03005e38146fc85ad14fa23c40d940618262014c02180e1197a000c02180b900c2044c02985ab0085044e2ee91d702d102e6029804301c200bc05c813f022614e471688c50b5a0d8a09fc0b900a6010c070813f0282067c02180e100a604fc29c8cba833f17c42ee8053008603848eb800b034614e470a8955033e22b20d1c5391bfd050601785391c5904fe05c85dd00a6010c070802f15e22ae4574846f23ae16b43228bef0015044e02180e100a6421c55c8ae9159e176c2d68a94817302e4029804301c214e471540b980a6010c0708aee80c3014c02180e10171014e0018113051a0184029843900860fd40ed8e9100d65ae4085406b805e33b42e68d0480c3000c02181131f8617cc02983f508724f4c42f888f12aa215c48881e113d203840a0806b027e10e471f8d8900c208acb378d308283014c0218003022627a40b4413f80a617cc02183f508723ba43748461125a5aa2089c053090a4562035c053008617cc1fa843927a6217c44789550601014e0018053003201ac02193570016169c0ed860f13cd03c60cd96a4811f00bc047405380a6010c2e68211027d014e02988e50085014e001910b1a0204fc03580530086050407885f10086067c45689550225067e30185eb10e61324b098f6a8283000c7f591d7005206742ed85391026390c3ff938b12a634d209fc06b008604fc9ab81db217504fe035935700a6010c001813f0b9a111458390c70d921b444d28346827f01ac9ab8b1c80d73a4c8a7804280a7014c0358043851605745c3813f008604e4001814102d3002c00cc709003105060a0828b0a0d05061458bd0827f010c145820e8263442c00141239342331a068c4572b2a1c2423c84dd21dd02e60178e308087010c9ab80b901a203dc0018ba1177a2f4414486271795034607b853f17962e841448bd0817303dc0624043952e000c02180a726c22bb2053c60f005e1eaa021c0430009027614d909480872c242118b1c8033180c93d81330245001600380f71959000e0218003014e001404e81df0be200644898805115e2c6a04ec0050086000c0538131013a21146568693164a2db4b198b76813b00140218003005e027409c8cad0d2603445bc409d800a010c00180b9013904c60028130803304fc002c003028224d400c8043014e287c0b4843907ea00148bb810a800b010c00180a7005e00120a0c0030032010c5ba413f8086305a098c043000600bc2af89e30086000c0538b2501362db2068c69316a62c94a298b688173029c01780f716562da437484de813b010c12f8a8a8087034404e8003126a010c05c813903b611b42f880a70262169c00587751226200c48881d88263034404e8003126a19f402185f1014e184c4578805122615cc63b40d1813a076c05c813901a2010c2f88003014e19f409889550c26234c65696af07ea0baa098c8af116e20143e88913214a30fc2e68c4681a3027402185f101a202e409c81db08da000c0538131027e184c469800b02821ba44c0891d0fa24294b5741418c1648542648122827f027400181312d76010c2f880d112aa02e429a860b08da029c2ee8b4924f23a7417184410eae4a241fa91dd10ae391c7748223122220d423d86e906a61e442978a0f0ebe041c0e083e28263027405c813903b6010c00180a70262169c0058a7b0be212d425d8baa8263027402185f101a2255405c86130bba044e29c8ec481a3010c2f8846d115a24443c986e90006029c04e88b70fa2429430580b90272076c30780d12d7614bc0988123001625bc08941238a5217acb0984c70bae28342a383968227010c2f8846d115a24443c986e9013a000c3058529096e14bc08380a7116e1f4485286f10de61e4445887ff115e222c449883501723fac3b0914f24f228c473c8d8102e649d49cc82e3133a067c3a683310c46209414740d1808622b44888003014e027445b87d1214a128473a85cd1d1d02e6001809d0172211417d80a681730274021846d0be2000c05380b901a22cac3748981122a246c48e8805111e1f4448989550b09034605c809d03b6010c23685f10006029c55882f701a204ec3ba40d183b60bdc85b88c881730274021846d0be2000c05390d71612176c0dc8afc813b02e4068809d0006029c09c8b33022632b45e88edb2c66531c5ac411381362eca05cc0030172001caf980d1027232b4a26809d0086029c071c02f13421dfc7f0873701363912068c0b90006211409140b9813a010c23685f10006029c05c80e3028210e445d813f10ae2164488909f0f261ba408984af0a6a177409c846d165a0de43e780d10015044e00180a7027e2164402809d021d038e05c8139013a010c23685f10006029c0718007195a044c2ee84230a72050409f912d26364c3c42b87450e921d9448880d10f261bc48f988d112fe1ed20a0c09d0172000c05381390305044e09c8007195a000c05382e70272001c6568003014e311c04d8e7881730274021846d0006))) (q (ReplayFast.packedGroup 6 0x54b2035c0031bc5014e74980530f4a010a029cdeb1a022c7402995911dd501860018ebc80b7000c58a405380a63a4a02cc0031dcd014e02187a31de1010e0018ee48083000c743402f87d23d92003c1270c0605dc9f7814c800b049c8f3898902ee4502001c0032216001c0ae80050082000c229802f00a6016c021805921ce24548ea40598186010e003804102ba000c021805b00a61774017800508a656ac08490e7186d014e017800702ba0014029808f00b2048c02dc007008242f400140598bbe001c0ae800501ee0104001936108de56ac85e8e39087a27bc06e4053805e010c5f580070082000c0ae8005008656ac85e8c38805f001c0ae800501ee000c020845300a600bc87388af018a50ca017c0530bba001c0ae80050bde000c9b08043005e2fb46248461087e44d42cf8c5e80a7016c003815d01ee000c9b0802f164234144f78e96800f000c00380590c4e014c00380590a7e387a02cc00700d6211404d80610be2016422580a70c6601ac003805316561ba40f58df8814f01ac00380f700a6000c5c2856f170214cc4c48b7c80c30164035809b000e03dc0298003005e38b45c591590c72018499b8e2280d7026c029806b0be2029c05c8cbf220232d205cc0b9014e001c029800301c216b42d8811281c301ac05c809b0bbe042a05cc09b0bbe029c03591d700a6387a053c00701ee014c5c340618136014c001802f100a427ca0f8fff27da033c3108d6c800f000c05c828d01c614d402c80a7090a001c0708a530172014c001806115ee32ca030c0e3021e04c403093b7100a01640538485000e03844238a5280c30164098810f0be204fc880806100a63582070c131021e17c409f80e30bbe018405c805323ae169c9d680e0827f04c40718061000e02e402980030c1e2d549db8535100a2df445787092b8225945bf413180a6010c0988c25154602e400185350e125704610413180a6010c05c8007164e5214001810f23ae0a345ed410f80c2001c05c80530086000c0178af1185e2e2c6b693b7100a22bc384963d0a6a388cae08e0e80c3029c0038053195a04c409f8061021e167c5bf413f827e010c02980a70172000ca428cad000e2e248eb85cb0dc632fc0cf8df4827f04c4053800700a600bc5c5810f1c6504c60218053014e02e40019485195a001c0178c2f164e475c2e586e317b6067c60e40e18b4a323a02cc0531c5d001e029802f000e001402c80a7089e038405380070136014c0178e33018a0182087ccad0b4e0182071c05315d9038692f818a8173014c1bb409b8086014c615406b805e38c4029c06b00a602e404d81ab046e32b400580030c1e42ec10c9013276e180c25f96df100619d409a96b8817302e4029800700b203140028007089e010c92f80e2818b001c02c802f201d02e6029802f01720314b5790bb208a0be4a2980592025031602980b9000600bc003800500b2167c9348f8d201e27bc52686b919d102e6021876f0e8e001204dc0430edd01ae02980f70006183c17c89890431014e06285df00d617c430988af100a244c45684430172026c02980f7000600bc070846906aa191442586e905c2190425640e1967a18e408c40c580a6026c03580b9027e00bc0018043018a172c632863917d103165ee8639018a30ca035c0b900a6000c02d85df01c2244c40288af0c2617b4a54806a81c3014c05c80f7000600bc5a5856f0c722f02062c98710a902e60298139018a02e42f980030652177c22181a70c2605d40b388ad115e0d6431e40b980a6031404d80b9008604c47f58c36818b026c02980f7008603842ef8443034e05b406240e1805e2cdc61d829d18f5026e0298003065204e404d85f101c2177c2218613115a22bc40283251a1e05d40b383591226162425640e180a6043c070413f81ee010c0018b230ade18e459740e181c2000a087c04300a6026c087813198ca19f4085410f81ee010c599867d23ad042e2378c0c81c31624061c04317d102e607b81308137016c22185df00a603dc00180b9013605b40d3858900d5026e07b802f176e2f04061960f169501860018cad089e26f4a19405b8086075a029c043000600bc33e805b00a617c430988ad115e22dc48888050fa20184221813f12260c94a9592d9019e2e341498007218e42e4364862b21ee38d2030c04300a6316c02181a280a7016c0218003005e13a40a080530172002c09f80e10be6203448781690a6a443ca478a8480a7050401780050136014c1a8405b808619f4001805b0be2184c45788b7100a1f440d9844312260c94687952b019e018408791ff218e42e4a3386c90c562d6487b8b2880c3010c33e805b0be2184c4578805036654ac2218003000e01840c18463021619141e583f30dd258fc69c4183808619f402d85f10c2622bc40281b31226060a0d9c04318b6010c02d81a3ab9231da0cfc47905de113c87b8435020203bc1b382ad0efa009a02dc043005e05040cf800500b650ca0cfc141000602e4005813f01c217cc406890f02d259ac0354169805e42845ea409b8282000c0178007000a113c04d9433137a3b320a0c043005e317c63d85cd0846001459b413f995a001402185df0c2622bc40289131a1e54ac8ff93ad16b104c60218b3280a710e402181b70bde014c22e9136817300bc96980b881c332b40028043036e) (q (ReplayFast.packedGroup 6 0x47421d813102c6059c296818b1a0233fc68185e50da2430423185f5149a4c744818cc707ca0fcc4888c890f260ed43c8418b82ea3b24a9590d12ae105d617f849882a732241f9815282d30adc4ae416782c6059c680963319d1059e4ed8167237258cca2b8eca82cf059c7784163997a38c40aec46128ae46e2098c11d18f230ac63b8be902ba04c460b818b030a2fda098c46308760b8c62d90cf095e0fcc481890b17ee212c419841d2729036e06680da823b069c0cf8003034e058c0b48c6d1b3e3b9c3d88003026233e413294fd023a378cb0f8e552ada0f3c6a14131800651fc72a800308fa3b944fd870504a61dc43bb872d0c86197c93387bd026205d20b4c1a702c605a40d1938d1b55068e96a968b25e24abc73083e7219e3b2a0b4c1a7036e05a468084611d9254ac49388031a9a425c05692e928e505a60d381a3036e060c0da933902d106d609c81d719d205e42a284af1a2a24347be8491036a276496b41d78bee58cc52283711ba906de60381b7271a2fa20dbc46118ee316c86783f317ee02b498c41a3834e058c0db81a32d164e346d641a383463bac0dcc79f1de1068e0d196330f3e3b0a0d1cd0308c2068c6a78de11d9506de639879f18f106ce05786b6835703ec99f41a782c630ac70f8e2f1c62069cb458cbc834f28246b481390bee0dc499c8db683474e54b4780cf020e507c8f29472833f31945558edc8317118c1f990cf18b5058e3c6816303071c643d4416382c635a45ca8e2882eb2164645416382c608f46034169ac66363a0b1cb9502c5059e21c93df1d91058e775849918e5057661b89f11ec904fe001813e828306fc949413f8eb2256c7f6413180061f7208ac0031d45044e00180251a85042e02e80f78bd202d602992f7001501760018a5680a7014c9c280b880a7014c02e80b508e64b6c8c98209124102d6017805d00a6058c05a810b197a38bc4db8e30816b00bc700409d8bc2349a017c09d00a6114402e937502261ce43d1802f25b6059408a80f721f2033c3d29087016a04c47618e450da220c2098c4450e96178425780c51216396c41986d1061503de2228d1f01ee34da08ace611d9624946a7402f9a02353472f802f1de1044eb0c809c816b363c2a28d150b4233dc6c2409d80ba014c089879f013a02d408a81312216157c2128915213e04fa098c79f1de2340472f860108fe1a9a08ac4390f3e17dc08a8e611cbe39143a5810f8bc244b205ac09d00ba044c3cf82f10abe215204ec05300ba044c3cf92f10262027405a8d030bea043c09fc4af19d1043e3cf8d0308c610e4481890f12221f443c993430dd21d7c24483e507e625dc64440b580ba02744db879f021e3b2a04ed2f100a61e7c2af8d011de217dc230809d1b5655c442b9097122251c411a87932686041c0cb86e90ebe33dc4d5409d88f2027405a413180a6017408992f119a61e7c74a846f0bea28ac749914b1cee15142f084af120624244888851111a1e4c3c886bf0ec21d9438c832919ee464c37a892b0b3a236c2ab84a90f81044e08587a8821f11843a5947c8217017452a805280bb000c02e8e2481ef1d2c2f080c480bb000c02e875912b6014c228937501ee4b3406e8f5101c503de07b805300ba157c47682950213000c72940f7ac320172071c0031a850176001804100861114029805d02c603847b08cf881c3000c72a405d80a61ec4020804300ba000c181816319f211848678ebc80bb01743d540dd8006367a02ec70709020a44203897700ba0d243bb82f5145e4622061c00319f1014e02980c3270a36dc061938500a6037439c87a301c232f471880e30f4a38a2071ce170bc239748438d6881bb1fe4061938500a6038406e80e3087e026c65e40e3a70a3802070c0c3270a014c71740dd81864e140298aec818b45d43c340c380a6029c05cc00300d22c52053c0031c49014e3fc80c519d203140618d030bea014c05380b90bd2270c2a2874b0bc212bc4818909122222343c986e90bfa44fc2ce80dc818b029c02980e10bee0312070c05301862c7c05c836f21c62c2448189090a8a1d2c2f08911111a33dc2fe936716061ba42d080dda8224dfc2ad40c381721e7c06180a70172014c2af8cff13b632a46748545219e037467b8cdc81bb33a4257890b10663df468a816506fa238481781031935030e06180a70bee014c062c461088a5b5424694f71ba9030e56080b90f3e029c05c85e900a633dc2308b1716122b8458185450b42433c68a92b702ca46fc56b40b9800633e402980a700b6000c2fb84452daa378a053c0c501721e9405340b9814e0104001855f2c321e8472940a78172029c06280531baa4b6c0b285451a2a168467b8dce8173029c05c80dd19fe421c87c80cf0f46014c68185f5018633a206eccd3017302e405380c500a6037476192db02ca15141c08d1481bb014c84390f9019e1e8c2fb80c32b223b2a061c74b0bc203740618dac81bb0b8c18640c586de452c51b40b9814e014c05c8abb156e2afc3d18abd158a17d4061cf69265d02e657080a700a62bf43d19087162e2c7c5848ad70bc23972053c00319f2000c6f1805b00a6000c235810d0bee11147438ebd0f4e12bc23b8903121e425c41a8b97047239540cb84050842214c17190871b3d014e6f58d0100a62c7421c809b8bee5b52047c45f27d6) (ReplayFast.packedGroup 6 0x2e44228041024a48ec21088450082049491d815d10ae20d459586e9066505763ab815c86ff513425885b906fd12c68c984b0896b54ac03044b1a766025a256c5e3095710f4254d4ef13210726b4588450e321eb20e1c063024a50a4b6284310386072412295a12425128e1ff9332893f1bbc9b588e7198a127c48a44a18932135c7a34499892613ac26a8f3e892713bc27688a8891f09541ed448993fa47f220dc4fd0d6d0fce7d183f31e190fe626484c30b850fce0ee8f8287e30fc47e386531f7d0fc632b86551fe90ee61dc8d2487af0fe41f88e3887a315ecb6d43bf80e613e448343b987f20fbc68f43a588c20e7e21f83be86fb10f467841739c5205cc62c436b88c622e21a5c54903210cfe36893c885e347bc1788e8486631b44224845d07de4c72187c84503075a2c0c1430d88c253eca3943078b460c1a184c5f510ea4d0a10ac14504290c1e1fa81730b050bee71482e914d60bd215ac0dd04b2029a133c5fd04cd09f62bd854c84cf45ac1cf852e84a3179c67a933e845b329c483916a84233dac03c918c840b18941dc41b788d6043441d952c832b1104512418780ce0ab204bc0b900b9019e0ed83f308360f9402083f5014e01a402d80970f56076c1f987b100820fd4053806900b6106c1b083e508fa061c38383d7288606543e68973085a019a0c3c04107ea029c034805b290601ac06e80410eae2164402818680cf0d8438382912886275c0ca83d10696019c334409780860d8497f845304d2025c3a0925b290e058a0dac4550459061e0218163288a01820aec2930516536c14e40f388a610d49e1941b01e60812089c32514b60382062d1850e59005603180fb018a36eca4b9319012a02840568849030e18a4318836b0a9609f435981b7036a05747af9377002a487c92c811282bb018c98c8849030e152c07d8dbb292e03140da85d7012a0dac0db86370c620524265918f02ba113c8c18496836b18a405085d10421061e6dd8187263202846dd80fb0c4a06d4108d1fd0a35081621595be836b4c6405080ad018a189413e809501f6052403185d3036a0574227831d086610c424b81b783fe08120dac4c70b361a2cadb41878dba05fe07d84890a39031607d815100c603ec0a68121024e05fc9bc84530292520405780a11092409c24793cb061e1b2417d93210a3649942e985d90dd2230480496d1040206c4945956b074a0c4c3a0818708ee084406282b5200206d47f884e120d906d60db8251060e4d740da4187830e099a17dc06301f6053409080af10920c3c265863102fe4de405093cb08a62fec28d85d32da24a2ca8440c5869a08e41ac80c50691084619f833106120c2c108830d08964c0a15ac5a1036e09440da837d018b112c062426784ce0d5c17d832b0b420ad20c3c4850f6105fe031818702fe21249da4491800610fc98e448f81f61474a518489a54e0c82243c4e30c9d11fe7e48f010cf20abcae3865f1f7511b62fb819d14ed000e00194f088b7000cae74457800616a2220c00312b5109600185408847000c5dc44218006587220ec0032c3d106e00194fe80d3000c03443f38006558a1f5c003297d0fa6001952687cf000c72543e380062d0a1e7c00316b90f2e0018b708783000c6f243b5800614f21d5c00314c10e5e0018c6e871b000c7584387800630d21c0c0031be10df60018e3a86f3000c71b43778006395a1b9c0031cb10dc60018ce486c7000c5d74359800639021abc0031ce50d460018dd2869b000c75f434980063b021a3c0031b290cfe0018cee8663000c630432b800639f2192c0031da10c360018ece8617000c769430980063b52183c00319b50c0e0018cb88603000c66742fd80062e7217dc0031ccd0be60018d6485ef000c5c142f58006384a175c0031bf90ba60018e2685cf000c5c842c780062f22162c00317850afe0018b30856f000c5e342ad80062f1214ec0031ae50a4e0018da0851f000c64c428b800635f2144c0031a310a160018d1084f3000c64342678006348a132c0031a89097e0018c4284a7000c63842518006313211ec003184d08e60018c56846f000c6a3422b800634ca112c00317e9088e001853a843b000c60942118006376a107c0031b9107ae0018c6a83bf000c75d41d980063b8a0ebc00319f506de0018ea4836b000c75341a7825225420d1c5b713d501f691787f90b861fe42f491dd128648d48d5887d00fa22f4114419f92721a842148863064d062e2ac92f90aad061632f82c482eb1b8cb13416980e6132a0b3c40f221a34a423b82bf08620174134861b211a15443d34163800631b20aec04102a7000c06d8c6d00063894098c0031dca0476001964a81b704c408e968b01b633cc6328edd05fe1e7c76b40db85fa5a2c2ff843b01b605743cf816302ce340467f90c1121e1f446958cc7030a054a0b3c2fd02ea3baca3f8e5f030a237c13c86b71a9a0e1c75541638876276c0b18ca91a0205a467f416382ea37ac76496310ead05767178cbd0f3e0bfc71440db985631dc3cf8c7302ba305c96a8be908c2036c4f8875d2285036e6158c7718e6057460b85ff05fa036c46f8bf704f21adc62787590eba096434b902482bb1b4422f82e30c96290c61b885925e21c0c95b8be8826304740988edf1c3e057467992f125aa39349448dde82bb057476f4131a902))))) (q (q (q (ReplayFast.packedGroup 6 0x3914978899f22dd00be0ac8441005e03fe3d2914a805f007c09c802f17663b2c22085e708c60fd44f48a4d0c9245bc722885b0c02460423d87ff236a167411f8951032e03fc11381f282b31e7c220412992e21102066c7a50881007e220801f0f4a03341bf815902522bb20acc441019a0dfc0e39309185503368a5801f1c5e385c2f0844122de0d7c61581590f3e38c407c937d02fe03340ae8151170e05f4424417fa6fa03e498585e90bfa4d7c4cd91052466299c955852882bb4c2c6b48e2f087e31f46f98479261603e4b4a8f59085a1b2488f89032ccd05668b7835f18562bb40858129803e11043d28b87025245bc220801f1c5e385c2f0914b087e0dcc0ac8c2b02de12a43e78db7222a35a20acc12922de1104866812fa77201f2094c4410bfa007c71787a522960da48d6923d10ad007e7178441025205748b7801f1856267c3d18e30803f007c576812902ba45bc7148e2f1c2e178422087a31c6204bc02990871b3a35a412c86d12bda1ba49a985371c1504be7178e29025211043d18e3102ba45bc70b85e1025e35a412c86d12d3e1e22097c12908821e8c718815d22de007c5768e292b2236dc23992db21f201340c8815908a20bbc21a401f82524d5c220812902ba45bc7148e171c5e30ac225801f170e52cc401880d1222243c3d18a731c6104a62208129170e452c0bf916f025e437c2f392f702a603e49be93250b7a2712097c139021604bc6154129a29605fc8b784611c5e38a470b85e103b604a46938d692b624c6a0bfd14b1c5238bc70b85e108820dfc5c38129210e35a419886d11be611ec0bf91a882532e1c0948c2a82ff178498d845f026a36da0aec4410f460dfc5c38e29088221145768935185638bc70b816f02fe3674a2f93c91ad21b240ae933e82ff0dfc7178e31170e385c2d185e108821ea40bf916f0c0224d461580bf02de3e0496493c90c2e201c364888d0a9d05fe5c38e170b4615142fa8441033a17f44d18571096e45ac0838d0d102e246c8d29366803f38bc220837f22de17f43d18e310f4a38a42f388df25ee382c29b90df26ae30ac225817f1b6e007c8f38127015a02547b18f1c82ff385c2f08e5d0dde35a4af686c902fd0dfe88584411b6e0dfc30088df1c161e9471488450a6e2bb21bfc37f18562584085437f9c5e452c7ba844086e7118c1b4c79f1c610d7e7178e170bc2452c21f844108c2123498d88590d9220144ef821e838f11040e392d522de385c717914b08c2085c1cf816f170e179c97b80da838f38bc8a584411eea36da097ce2f15be56a2094ce172296576c406890f100a2164401909702de10f47178e2928ba23bc86093c92ae60b146db8d690d9237cc23c8ba90522589c1af8d9d22a232f4094812f127a071a1afc4410bce271a19fce291dd61d2c761433d8ee60da439f4337887e1124145425f84be0bac21e823c84bf10e4221825e86670c04175825f2d260d5a18ec0d30211071e0e3908b004d04ae7c787211f21047622782ef245a047407d812b06390476177811c85f3501440a42f585a61ada173c4990926128479e42db9dda4b9c72d40a381464ae2163c2df26620b52162c1471a990a1e7ce81dd1efd04760028473024e274a076c62914b900160768005024e17f48f39193243a14aa00fd08f003e4d5c615401f81da4b548478cbd000a1d7c84780ed023a007c7189447122a427c3d28e29218238ba08ed08f023a0bbc6b4411d800a0a1c1e4811c850f03b496a8005211e48b43d287a3197a35a47188e290ebe511c47a8e2e81db423c0538589018600143af801f050e010a00fc0050f2e03b41e4801e81db00143cb80ec8577037436881d8850f0164a238915213e12bc030426f814e0ab41fb80e2823b11cc9a04005800a047402141eb867e03720a3cd370e96346a08ec147000a423c08e80a6828f07ac002c147080610140024259888a11246b44005824e00148c9916b23ce0efc461421d92e602ea0f5d35702c5051e07681eb043a11e4490908f22f610ac22783db07ba0a441a18685019a09bc0a383c501c60a1c15d825905d20be471486d11fb63eec9f0945884b30fdc7de8f7b04b205b460342bb85ee59bc1e742878d0a1ca4a2c8fba828f1e046a08849028d09be0a686e704a7057c124c5e7294d091681f90190576418a10ec479261907ae19e922a82e738a40b6817283bf10241d041c3a31a034a0c4c6a30e2d05ae13782da824b2bf41f78af481a7034c53d80d3126a17ac3d5886b0f61034e9dc8043024a034c1bf816b06c6116ca13416bac660afc745838682bb0dfc08080ef0e4e091405f83ba82ab05bc17a4125814e034e05c968b0172070c05c81c906fe034c09283cb0c4e0b12092c0b9108a019c06980b9024a48ec4228041084206240e48155051a0874502835082ab07ac50281de81a702e40c4884500823024092923b08420dbc1bf8253058e0dcc19980d3079e0b9c59591b90dd22192069cc09108a07240ae885710b224444258805213e1e3c0698387066e2192069c2492592507c9f690ab02aa05ac326873101a60a741af86cd0c45034e12488650de21ed414388d101a647ca1b9c2e301b90b1e1cb8377056e0fbc502834c84a7108412982c706e60fbc5028348866702e40c4884500823024092923b08420dfc19983cf05ce2caca0e91b88667) (q (ReplayFast.packedGroup 6 0x7a619681270a96092402d4017802e032e28a9287254e461c06541e39e3240ba065d287254e040c0f1852309e2186402d40178cd6015c94f9287254e0b0c081801703c613c426682ab0b32032c291861883c7179c28982368197149439681d90e3608ac0f1823c802f44240818057254e13c4266928705860aac3358599253e08b400b80cb02be149411882490a221cb40ec822b03d208f61da92a30001032e02b9109045a0f3408192a7250e01fc12b8027018e032c12691af133208f428f86c926562b5c57093d915f9093606383130a3e08f62f38237a30e016a00bc0570cd6055c00b80cb27f20e4c95d827e8463057c90341038cd616640818ac8845b0d041e9910884573cac38f8f2c820704e402b869500fe19ac11580c7004e144c08194bb240e152c2928a3c820708ac289807f018e040c33391ae845719ac2cc8a28845315ec26542279a422fc40bc8d16843b01bc10e41ed80de567c47481d082b305647ec40d781ae2fca0f1cefb03da078c7d741af835e3a02112cec302de31ca10fc50305e9086e7ed871d1fb9008e0118fda843305bc73b41fd82a63a320f0c09522f1071e331915e837b01a405341b988c220020d7c5a31ced06a631a8b0e834b02fc3ac844104de026c7c9419f8432171c3ac80bf0882026c7cb419983320f5c9608ba083330ee45a84125824a2a5a044c089019905fe28582e7019905f622b82ac82e3142426880cc82cf039c0aec2b501c5056638f8fdc82ab0c5492041478bf611c4228886325b617ac12496130d420d2c7b583fd0d3105062fe8715241246342978133287104764b09308822b0ffc48f410d84a2147c11688c2819b051c75680cd1cd6118c08a810d0282313a086c115021a337406fd22f0bfa17a406f819f00f904360868ea9028e3ab40668e6b022a515cb5d88572ae23612086c115028e3ab40668e6b021a3374a2b885722ba24cc6c2410d819a39ac0a38ead08c604548858dcf0dde421c6c2843b2be20b8c42b934901be11ec71e40cd82aa3aac0a38ead019a04e408a811d19ba18049d385e72676043448189112216373cac6857d0015043608a811d19ba18040a380cd126a313c99d85e728be36149d381591b7e28fc0864159822a047466e81471d5a24d4627860126764fb4364815921561d042f393a71b9e15f4750810d2b1a4bc4a6f8915175a3d3470541598bce4e9c49a875503fa512c290411d828e3ab406695911b9e047419c9087189d04766c284490da204749c08788823b04540a3969f1d5903360a38ead160605541878cdd1d5603346e78473023a00146c28e9b1c7a112436885e1073a379a066ceab160605541878cdd028e3ab451c80cd26ae313a0aac1150f4a3aa20a3c147022a1e8c08a879f1d523aac735843f022a3374230848d10b226a462790871b0a4e046934147822a120ca1d8dcf01be313c3d18e6b08be050621e848d10b226a475540df949601f2060c1a107de20b204dc09b057e0bdc0bc83628137116c0aa823c806f4a9c952400d85fe17942fb8461087e0c34246839f2636582c42b88590d96425c1268805046a507c0d481a5018200dc00680df0f7e1eec04d82ed107e1f4c426873306f61f1a098c14f1452016a086c77f1fc2191c75640ff89024d3a073d08701ce03fc08681710185043600a8d2901fe05040ac805b0556030c070806b021a0a0cb26814681cf34a40a08159210e04c4155815d01ce0bbc2dd415d870211dc155832905061824a1e8fc881ff513423a81410556113c92f849702121e8430688bf2d020b9407f414182ba05040b3823702b20a248438225002a016c13c817f294205f4408417f850a0ce4132417d900a12d20b8c04300b20ce40b14141802a057414a8043210e058c0b8815d0282165413c414182fe58cc00a805b02e2101423b844f0282002c03580e308d604340be952c828305c4202815d02b2005402d844f02820cf43ac822b06a2110414b8299021a1b74ae18f6e82ff05c4202908702ba11dc0ac801500b6113c11e830305120ba4073810d08d605f4a39800b0282086c19e93690eb2110414b870b222610cc7b791970cc905f62f2844b1022201484f87bd043e1e2413680cf0d920c8c17082f304aa547a0b8d08702ba11dc0ac8015089e038c2078171070e0e041bb963306b105c602d8131047a0c0c17480e7021a119c2258759088242ac8218f6f120659f484b94d504620b841d984352cf241aa098c13102c5057645080e282b3005405c414781c201ac06180a7035e0c92094c01500b503fe23b847e81ab11346c340d18e5e1aec3b38750819b179472e849e805f17a447082292b7601b48d54009819a04e400f914b08c20024017874b17a2042c63b952b100a2164b34402f8272110407f8c5b01ee2eca004d14b08c2007c21c844107ea05647648a45005e03fc62d87450e9204a46ea879f1d9617e40f086491dd20dac5618e4510ae216437486770332425c41788410eda035447988f9020e1f040de80d127421aec0b88d8f0012051a0acc01f0e9611048a5815d1bd61e7c77883071dba11840be815901a905f684b88572cd10576230810d0c92215c84b80d5037105660839002825326fc0ac40ff9d9200bc6ce81291766007c22080ff2a9a05663cf8eca805f007c764844102b23b2c0178c5b019a452caa68a4d1766) (ReplayFast.packedGroup 6 0x1024a5541d7908a075c056840f029e479c16a810707820a042359548856f0d34402909f25ae272417d82b7081a0cc217ec6ab057e197c32e865905e6016c0e48e9303ae14749cd83210a32118406781630526176464b95f085e7196432e85b485830b0438e904f05323cb2175d04f04da4162160c2c104da0a0c79b42c1a0de0a647a041b9a35e4e1c9038170803b00749ab8e80803b121400e871903721ea200eced7003a1e94740401d9dba3ad476b82eb003a163416042438162274200ecbbd01f2528c00e41b9ad161e8c2ff969501f24df4a41933b086e05440b2859d040e0204740824319e606e45de42eb8f3e3b7a14dc29b1e0a0a54785429b84ca0a6a160d4831c3d0a6e14c8ff2851f3c447004233a2961d641588d24811711e4459808b2345086610c907105063ce210cc2990649083e3bf8fe113aa06f20e5c2db10a906f61818d3c8207040c58441a5843231120c7c0d30f55059e0b38ff304da3fe20b3c29504f23fba088c479024e4ff438493bd0536590433340d38082031404b8015031e054c9ed82c0818b031488580d3018a058c02080c3030e322c42b90972c2a002c8a882ac81a71ec4069811108320692088d1570189034e06293db017103160c38043055a034c0b180c50222000c2f2813b014d04462f28301031e0442069d68d01a6058c2f2805b037a0104035845f0275044617e820f05d6551419540c58f62031406981cb0b82092c7eb40c58082000c0b18111162602e4245885710b2425c48888052b02031414783e30466059a062cb13091621644028857212e0bcc906941f0d92033c0628151029a4af408396cf28e60d1a179c3c1056e5a241854111808201ac02181630bca117c229847d241a0d9436480cf06461b841798110858307841608021023618fa160d389058206c43c0884902a10b062008361041a508c05684291fed094e12981c90185094e0cd80e08137026c22080bf0eb23e120eac759013602fc7cb40d381a62f2c3cf82ac81a71c6406980390f621c64069860d0906179c1249193117e43240ea832682c32e845ba8f751665034e06985e714ea477a01cc039055901be01080130db500e63d18bd30f4a00e49d3802b17a22ccc4cf8b4680730ab42fe85e70072074c23a909a8073179c3d1913f00de094c015833912e6298c54b8ac9058203bc0b0803906810ce623885e7227e0704197824903ab170c2f384b30a9a441428c862920b901be12985e700de0ce4124815f03aa07442389181065e13fc0229104867301bc05b95bb0671094e422834904a618b21a4c5e7029e054403a86e70bfa595a0b0c0850492058438643418bfa179c295826709e2146219ec2e31f990cee28d923322be0542004d16f0012437a196c32d049246342a583b08673012c8824331a1ba1bdc30d405380a6002a194cf0b04f23c1a192c26d1e850c56063910483d30b7416f88b303d10c3e2fe8a6c85db487417643039a3e1da46a742f7903a3bc2172cef90ada3c1a000c00105ca1f5a176c8b307bd0b9644282e485cf10e452342c192e6329c7a941ab8dc606aa154c8570cdd0a76160835b06ba109a145d4b52bb5059e1b881672b02180c580834884bf0a2c14e8347051e296c60341ff86c6059e1ab83712af60e320aac5f7033a425c44985b30ae2041c4bd40db8b72036a047c20b23260554af981550802029c0aa8401080a023c057810b01c607fc020408f82aa101420081670216023c9dc80e30082029c0ffc16301863784030408f82aa100420281670216097c02d81ff07ca002c02080a70552477c0618461011e17dcb34806b10ae425ca3881072412182438a83e10a610aa60b38155080a010407184010216058c053805908c6249c030428581da49020b3c0e302aa10140c981550802101402080a702a6208493e966f01b9055610580e302ce016c05782e701ce102c93e81550eb2110415a832500c20a14811415582ce016c0aa884923a2059c02d82a902ab059c02d82e7015e152417686b70f42055430189cc85db059c02d81ff041602541ca82e70816038c073927d22910b9e0b3805b05ce44843d842e781c60204035949101c1059e173840b01ce49f47dd840b02cd0ba607182b51f750b9e0348410811b133404642e5899a0ed2161c4cd2299000626680008447133411140cd8d2e0332043c08701990afe29b80cc8533138c066429589c20332144c4ed01990a162d080cc85071364066427989ae0332137c4d3019909b626780cc84cb13bc066425989d6033206dc48501b5093623e848e847b24d43d84231824208c20efc44d03bd00d601a84868473076c4be4153890a054a0d3c1a72d990616344818481ef04e407b423788ca5352118c00f142d07962fc81e4845b17842f282388423112c52890c083d34a9c0b841038b5e0332065c163018601642fc80e10f2a029a042c2ef089e11cc21a4057810a0332015c02b0e32470487c80f925b6059449a85e900ae464c84390f925b601342f487a30492056c2e18f6b0d4208440999625233e122428c405793fa002c8c9859d210e2f445b08b471766178422486d10a8a57b468a86e9170e230c8c68079126100ae3d28bca802f005c081866b0b3200ac0a7805a80574a9c2fe85e709e2186200bc0170cd6015c081834301960cec363869503d200aa115c5e70911))) (q (ReplayFast.packedGroup 6 0x4240c180cb089a4374205842f01ca368c0b140cb8306000c08486030086032c0b1923d088252c200ac183055a00540b180cb80ba016c9ab87aa802b17e400180430126085c065836f07560384abf819b1506204440b88e7213e246c85593ed01a2511a001c061211e06d400181d500c211c402e805b000a005408b840503c2125c215811102361a7c00981b11a823fdc07690ad04fe090c2df4111ad1e05343c08ff6800706d402e805b02ee000c0cf80bf2dbe071408d81108007017402d8161000506d6030811708a224ec96682e8822f045c02e80610482016a0c9c05d26ae016a069c0d32155060e04980c282c35b7c08d82b88253017409440b581064472049c30b01260c72041c04b02c101a6041805d80d20172041c1390bd2020c05a802a810717a402b89fd0f46020c0ed893503a61dfc09c800b1fc20be47cd408380ae020c87c92db009a04e4228893508e24d7c2db800b092e076c20183fd0eb20b148cc8c89033a3e9205cc5e70bfa05dc9f740978a8a168c465408f95c2060c6f440038326000c04781bf08e202e404b4003812e064c20280030c0606fc467925f0eb2110430e857f0aee05448f68218800706fc001821283571adc20381d70329034e87482208173025405680050172497a001c401080a034c3d880030f5503f635a924101f9065608580fd0d5d062643b820c811f101c047410b8d6e075c87640d380c2042c06987ae82f3118443c823482c301440a841358efe06a47f0412fa38a0f5430e40c5812611ec8d480c5026a37aa062c09325e22f44062812f18ee36ac06c8e9308be0df4717412f825e024a062c7a5012502ce059817a817310ac7fb4093812608f4af980b9012603143d740b9abe6024c0ec81c9017224d40b04093822e024caf98161a772075208bd08f00c1024e49a80608077168c2f1816f0a8a17d40ce846f0052401489790311022204c3b0880511161ffc3e589c90ab207c42b88653007609bc16180930e9d044e237846c80fb16f42db8bbd0b7a1e7c2db807d0232044c03381ab0b7a16dc01c8b47022e041c0a784f922d5045e5d08c090619044e23d896304761d4c08b81c1022351441b6407d8b7a1e7c2db80390222044c03e8bd317662d1c004846f17a251f45d041138232296408941118b6e16f43cf803900162f4c0888113152e2ecc59985e317a22e8423187cf16c2093c0b0411397a600e45a38bd1136e2e82088c5bd0b3a2ecc5998bd1170e05e4994406781f2054427f910480c31eac00ac30b00c2010c001800b0f420054029816301a602e40338323014d019e05c833306f100560308003027e170405c819480071e8408889fb08621bec00a80610f421c140da872d0d5a16fc00183e5070a061a001c705036a1cb400a81890616010c3d0811113f610bc0fd8609234e266c0018163045a2be41b28741019e21c200ac30b00c21e8408889fb08fa030c0fd83e9002a044c0b1401580c21e8400a805d022227ec23e81fb07d207fc2179365216a078414f86ff0ba6019cb6841ff8b8204fc20b903a836b1e84021801500ba04444fd847d0c12469c0fd833700c20c2c36481b507d208dc24885d90bc242d40ff41b582221cac364830b00861e8402e89fb08fa10a421781fb0c12469c0018705036a058c90693c928ee0f940c38165019e02b4a84939d27f60b720dac52f029203e40da8f5d0462046c8e7863a8223005402e87050c1201843cc82e304be1154182811106010c1638286092b8a1ab451185cf06422d3c9f9425fa7b61e8406982e30e0a182412f83e5030e02b4182872b05ba505c297430585c601743d0825f030e018406987c516220f9438286090e5a1ab488e85bf0a5e085428e425f82c6010c00a81fb061601843d080d307d608b4171870504be48341b286c9019e0c143968fbb0d5a3c22171c1fb0f42018418582e302c6034c06183e902250b8e4cd8043002a01740fd87050c121e84030830b0d9208dc22a811185c6227c08886c30643522c29742e39e36526429485eb0b1d08de0b180d307d60fa490641fb8f4201020eac4410b8204fc0ea406783f64df200ac01500c21704185806703a6108c7cf813f84960ab2033c7a12d76034a030c043027e01840b18375017101863d0830b042e034c030823700ce01041f58a04846f1e8409f830b01860ab411b821701a6038211bc0b90082119c00a844b01ba46e438280dd27b649ec035810705c608da09fc7a12b020c84156813f08220c94085939506420ab419280f902150c960b180a700820c8e030922701c104fe20e813e864311043ac806703b645947f6430bad16025a0a5c3170e5243cc07d8505096609240a5854b08b1066646381d7246d047686b8097023a0664181d2730215066649a830312b2105c0cc4303a3560d143008429047e11543f38157224644120ccc1991fa100c694b881b00610c06396802303b10bf617e829504da41ea17ed07504f241ba15dc2bb00850beea2788bf0f510bce05682b79e0a0a0c7f7429385323c320ebc65d0d52075c14981d883af197c32e86590d52075c15b851d27360c8406782f302c60aeca3b42eb8e3a0baa15bc6ab057e0bcc02d42938cb216d20ebc6ab057e197432c81d70b6a016a0ebc2fd0d56197c32e86590cb61aa42da851d019e0c849cd816305260adc41b81d7033e) (q (ReplayFast.packedGroup 6 0xa09fc94b000504f66258002826326a4001412fa31a000a094c9fd00050486a4e800282375b340014117a5ee000a088c8c30005042e8b58002821348bc00140ffa20a000a079c6150005039e2dc800281cb16dc00140e38bfa000a070c5bd000503763cf800281af1e9400140d58f46000a069c6190005034630b8002819717a400140c38bce000a05cd33b0005017602e8bca80f703fc001405d80ba056403d805d012502ce144907c81273f6c3908fd880f7000c2f3807b2466146c0a880030bfa012c2cc916b02424cec11584ff014d01ee0018515012602cc03d80730172029a059c05d0a2a02ca049c05d0a2a018c04980b3a3c605c2058c0a700e601ea052c00301720292053c003232601ac882807b028a029a003c0030bfa179c093800714d9029e48388c2814b000c2f389fd220a147c04193208137000c07c815126fa179c28d9193057a01aa04cc4ff012713e403dc0030bce146c0a2916a80d7000c2f38bfb22d6051419d405d80ba018c0a8806b0cba457a035c003220a017600185e7227e01740a781270006179c05c85c309fa13dc28c918d0cb2052c3604063a326000a02ec00300ba17f499d85030331017600181451185016e02d8299052a3d3a02dd07704ca3cea024d33f0005010e001804d1016055c0f689fd0bd244e2020c13d0bad00c611c88a4802b44fc001c0030f6200c40ed80150326026a00ac04100ba016c07d8015219610c48488108802b000c3d880030f4e0104065805d00b6018c020800300d6038c23b80432aea03ec024801523b2053409080f30866452413a827306260e6c438831680d70054001815903b1018e020804308a6005400181d907fa0d8423887a72a521824347879704aa1b94011404980820174031805a8087010402e805b26720342020c0d1008201749ed805a808301ac021809301860374001804902c607648608903106a01040f1825b04ba091c368844708d6084439193c90dd61bb40b2829d04ae042415a80d501c10106049804902c6042406e80310086030c03d80e302ca05b402080a68093064c0844031855a00c402e814900b5010600181d908d608440f1835304ae077a018c2ad02c6010407380150006076402e805b008603740188405000a233c03581e304ae4e440ae40318006039c15d804908164d84072803101c5012604980c301c2119c00180e701ba076402190c11206112c05383550422212c03582e10006017402d87a7024e1c5496e404182c6000c0ec80930252010c061804105fe0372018c015000600c415182a10c4a0814007827b048900c600a800303b2017402d80251f9602bc33880cd20c5005606880150212026402482c9006211dc0ca409982120394024407b8006010c0f581d88093000c02e87a700b60054344806100924b4493682a680930054344810900ba016c00282a5000645f403040318006017402d8049002a1a240308031000a1ec2030c6b703ae1aba018c177009200543448109119e58642028031054a545c00d800f02f500c6024805d00b60424b0c840508e2125c4678003002a06140bb868905560a5c7dd903529460854067812f1146010c220875920a201ec8218f2f0062416a024c0150596000c344804903ae1abc02e805b02121e9c23b90dd0592458403091e7223501ee0b1822d01a5018600d800f00f602ca024c015059655e409840158162018400a80030126017402d80a505a2012432f84530212039c84780d108ee43848fc86b722aa571c1c792a1132602642ea81d3062210d2052c061210e02940c780a500c2421c073908f0135029606880610212039c22780b1002a000c049805d00b611dc87082f5043e105427d80a50132035c08586050a923f3c2c98591222e47ec7ab410b812600e421181d3027d02c600187a703ae000c02e805b002a02c435786830c5e042c05682d300c2024c0c185c502fa045c08d81110499045e049842303a63edc065818680c30054001805d00b605dc08b806103ae0b4c05886af02161a0c343800302c21e9c0c1c00313261ec20b0c09303a617140b04061822e00540bb92bd0006024c02e805b0d6e026403081d32232445c08487a708ee1814ae3865b030610540cac9210135060e22683a880c3005400186b70a06140427d8061022e05dc084809315964c4c2c98423007204fe1258fae822f005495e8003022e046c3d894cd05d1046e001805d00b6075c16980b10329045e00a81770006024c02e805b0f4e1ec423e811b03ae0b4c05892370216264c08b411b80ba016c00187b10f4e00540bb86b7071613ec05285032b16046c220813f20bd046e02e805b0c0a1de40e68591023623f20bbc00300ba016c05681b282c30ebc2b283e6822f0f6c088c3670c59016623089b0802b017402d810926ae01640718163002a0424021844b0222045c073806b07ca000c0ec809300ba016c20184090186029c15680e104a60d5452483bd1005045e0b1806b01ba010c00181d900ba016c8f4833c822301748f3805a81a3000c3d34015802a0b5402c80e2802b017402d931900ba016c0688003002a03943d8410980061ec2072c0030cfd034632f805d00b64b1413f801325bd032e001826a80c3000c34e40598556017402d8fc91e020abc7dd801582a203eca5e400380c21e8402c80030f56010c02e805b002a) (ReplayFast.packedGroup 6 0x2d42020c5c3009e01748e6820300824a9c3b5900c80830104027405d809e47340a8804180a247f43148040809f013c02e8201239601149188201043a16040b3405d8f72013e0b891c7008345b40b0403380ae2b32018cfd504da3f4a012c041056d008e07080e70066017c0278023016a061c01280d70062080405692b51fc2019c06e81bd20720fb472690470ada3eb2018c0e101ce01ac011402581c2039c0118187016a00cc17986b68047013c02f80e701c2008c04a8207015a028402e92a7214e2fec990915f26fa0e9c312949902a600c415380251a924df406b80dd044e0bc40da8f9880bb008c07380e10161016e05381668047013c02f803301c2039c0a8814f00b6008c0b88079099603ec10281c480470384073803300be013c02d81e9029e020c990809300461894a5b8fcb1a91016e0f4814f01ba1dfc02d808326421cb429292631f9606f402e405b8efe05c402d88b3056606f2027c05f01c2023402780ad05be4a9c03b404f811a017c07380e1009e01ec049c08323f9013e046804f00be039c3148625012605440a780d101ba03b429386630f024cd439640938c4a023407080e702d200fc0b3408d80be013c06b803301ce038405a808d040e080405680fd0cb64dbc04980db24de0374142861c8127452c828408d81c2039c035c187016a00cc15b404f80be038403586b70356075c05681bb03620b1c0a8814f009e4102035c05f00d6497c23880050856023403b8095040202b47fb408d81aa497c07380e1010647f4076861d04021e040a8406b80be038404692a70106429c990803f02a2053c01180f901d21e04035820d0c361a649c4408d80be039c070807b80ee0804176816680ef039c0708151029e05c4459807909961a443c083de80cf0374178405f841605440a780e101f603d402f840f0816101413b80670a2a44745a691fd00621894a5b80d7067e0ac46a4406780be103c10580e701aa4f9c202803301c2035c35b805b037a0b6c066904a80bf082c0a880f501f6038402f92a702c64d8c206940a80bf082c0a880fb0186053c070805f0a2a019c03b8171040a063a03bc20500c1019e02f80e10416054428a80e700ce061c392812e80cf0374105820926fa0384073817111660b64107840102a608ca02fc20b02a203d4104937d029e039c0708163223a47f4011805f02a6019c203806b0e5a2304119406b81ce07f2033c6250822526416c807724c622cc88d872d00ba01ec16d405f81c2082c0a880f523fa18945a6911d04124df40a780cf04060f94073840d08023c7ca5b918b041e03747618c731d1a178c5328cfe80bb06cc833403381c20a5414c80e7006601740c38f2a80bb03840198041853209b4783403381c2129c07380b0806300c438c80330046067c0308687016a0b02011c0b30e42008c795828323c64152019c03f006600c402082fd004601cc0e08906808300fc019871900620184343905704da4132019c033007f02940354035814a170a019c0310066008c390904b04da034482a80730af6241a019c719033e018434382ea806300c427f8162806303840a8812b006200cc070806700ba00fc09c804126fa05cc01a81391f1213c427e92851faa3e3c3398fba808300fc39081451fb100c601980e100ce017401f8041011a00c4926814f0436017c06a8126806310640188f24806700cc780408da6fa05cc77a405f9dee3cac39081728067038401980a300be053c05f819102b6032c53e81b880bf00cc070806700ba3de40f38fd1059e024c0c1403385560384033805d007e3eec020803326fa05cc7bc40338ca200cc0a78139043614947ea805f011a1f5443382c3012613f47e9418d9f3607747bc4183a6fa05ca095c0f9017d019e09580e100ce02fa095c719007e04e40c18ef7006a3e2427884fd1f163e3c339812b1f75060e01f8f0100ca035c38c80e1027207740f38f9b1fa200d420c8413078e3f4c0c6812ba63246ba01fc12b007e01060a8804d01e6038405f80cb008104ae032803f02a204ac01f814f07e6031c03a802702be034407985d6828b13f40b1412b807e0394070850d12e60fca032c0e1039100fe27f806509fe140c27c80e501c204e483190571eda109438c80f3007d01960a2851c807f00fc3ac9068807f01740c1803f032a02fc00e916f033a3ec201fc33f209a418c82b812b1eda019401f4127824e46720e4c07d00b902ce05982831e1902ce0598ffa80ab01540ad90b1072102ce14981c9039a01240b18051038a447405941c5838a058a0e6c1c91e6e3d2c32e9315009107261328f37038a09647a441c5837e07062ba8160837f01240b0805123fa18a43128c110a99029e03980a6836b09e47ca41b384f209947a241a79d2a00a466941a38d0e01820cfc68300c1065695f9407008e11ec0e08aa48327405c263818f80f208a20c3c6f912ce053a01ec03d07f506165f493c91a01045e061811680070c54001418385f6000a00ec01d0005019e033800280fb01f400140db81b6000a0aac155000501be037800282fb0c3c001417b865a000a0bbcd3f000505060a08002828f051c00140df81be000a0b6c1a3000500ae0158002821b043400141638b6a000a0b0c249000500be017800282bb0944001415794b2000a0a6c2670005052e0d3800281ef03dc0014149933e)))) (q (q (ReplayFast.packedGroup 6 0x9a03bc0770132017c7f040778042026403b800b02fe030c07182e50bae026c049916c80ef04bc34180990136018c27e81630cb20584392924901c6485c352873d010a03fc03b93ff013d01de06189850f3601dc879409f825e038c295817b0d81026e00b80628133018c04ac0e50111024e31b86290062057c071852b025e01d404083271a1612cc394816327fe03fa048c021026901f6071814d00fa14aa03fc02115ea066c560402781ae01fc0719505026604b438485290186018c2bd80170122477427b84c1004e489404281ce812301fc0719505020e0a340028021001632246928f13061901fe06b800500fe344c6928d4d011b008c477407f80fe04740028bf68117008457e8aaf135a2c22043c021158101fe06b80dd000a3224043807f1a2635344df8d4e810f0014692407f80422b32032c0ab013e009a027d151102227d47644035806a397a026c1af10523a0201acdeb217a38ba010c09b006a038c0278161009a02e403f806522fa030c19d86e702be0082042c54b02c101fe04c803480f7095c28b407781920c6a039c19d02f10196032803480372f448ad801a806b018c02780348073001c01c40618b02064a02dc5450bc6025c0b78a111d2501164488260805b08945e54021831a3c0200dcec90ffa31da00bc0310b8500160718017000a030c00d84f101a5006e027801701c6030c069857b0b85001600b80e301860aac28d800500e6011403b84f901a5001600d8005055601844ea401b8556030c0b1801701c61a1c32c929d01a5005e155812f009e006c0b1924f002d006e155812f00c6006c394841a8037018c08582ab009e006c00286788037030c43781c70a3d005e08580c30a3621bc0b8401381fe13c409e40058186038c06982ab0036001494d80c309e215ec02d40058556006c34a807b22060f0c94d847901c6030c0b180d3000a004c06b8085092a07bc92a40138556006c03f807b0d2a058c94d91eb2412004c0e787a880270aac06180e3003601ec069803102c6058420c929b220642f400b857b1166152c89e83f103de1c641cc8223005a220c43382c31fa500160b186e50cc21b7c31480c30a360aac00d807b253601fc8f592092206005c01880870042004c0b0815b0116041400287a8811749342798418810f0aac061801b04fa058203dc2ab003601ec04882ab00f6006c34a81630cb24a74031407b8556005c3b580c3003601fc03d851b008a013c03184f9017501ee27a804b00ef013c05d40178036005c030401b8036042a037c0e3018602e4097851909e20712033d10b1b6d01860b193f501fd00fe0fc803e809f018c018c0e10062003c0cf81a3025d00c6070803101ce01e4027829a80bf04bc5c7816080630804018405b9166042c1a1812e807f018c018c03106060384073803f00be016c0258bfb038e4a9c085812f2a1601ec03692632801017e07080e700cd016e070816701c2039c018803f00e6241c07080d10222146c0b091970282001c00787a8807f001c0078033a3be1ea2018c117001e018c05780ad0d6e00fc02d402599e6048c681400780c6038408b80f3004a01dc00382010111001e007811700c6038406a80f3004a01dc003803100be457a018c11700c6038401980f3004a01dc0c48078804b018c0798093000e038408b800f004a0804b1a803102d203fc34694108063018c0708030804b00940d1829a806700cc08b80d527cd00ce031800f01c21014049811701aa3f840d482bf05b5006e460812e800f018c003924d041206b2003c01b00c6038400380c308e6045c00790dd00661254030810d02c60bbc953831e80c30584054808500de3c8a019c0c3245a01bc0868f2302c1006e92f806301c2045c00d8061080a11cc215808b00650186202801b00c64f3c9ba829104023c3a00dc47300c6038400780610d6e067c34490d326e9001e03180e1023e006c003407182ca2002026c15b072245c402680fe808f012c05b8071017a4a9c16b402f805e011c52f9383202d02062bc81d080fb13c40b14053833a2b02028c07d017100f666981b71b9500de23090d8804704c442c400f801e0384031400f80c6008c08b8051001e037409a400f80a2045c0298aaf1612178c5878545007a167400795f31582037458e8b1f2c662bb4200803712f2059a01bc361094e4a9c01b818b0852221c4444051807a003c028803080d701ac7f040519592071c024403d80a203fc007c00f010600f2007c03d022e061c4558053001e329c88e808c807b00f403180cf022e014414d80810416080490e807305da03747f080a70606002c09a82f70da6586c0be4051822e013e5fd8086807b018c08b81db02ce014485391fd254e03740768fe1012a3ff47fc8fc100f2082c10082071fc6013c7bf83b300790256031816701ba045c02891fd01da3f84049800b0ada013c10080788127008c031408d8dc6058a044c08300f1021e07180770536019e0cc806681070664097407b80da030c28f810d01de28d48cb407986520a0c1328ff880ef030c0df94092642004c00783d080d712947cd406781c64b1c097401d803a002a02fd19f025d017609f8048809f3e7413c8fa0808305544014033825e042c01988c107b100ce019804f239a01042c0832880670104073805d006602240438a9680670104073805d0066) (q (ReplayFast.packedGroup 6 0x1e0a01bc03f008500d600487a8805f030c4e3402b82be0202014c43d0181009e0618610803f009c6a4401b800e00aa00cc007028d003e0108ae08013002406b80191c72007c07180210012035c73b801b01ba3a54749800f0052032c06980270016005c7888e0108aa49c40ab83ff06c2504c0c08cd3034e3bcc067802f012620446e5803d089220bc9aa86e90d9201ba00fc0290196007a007c0d70012003c5d040298012035c0078ba10012035c62280d700123a4c07180b90012035c0d280e32592201c446800901ae16742f293c90d9239dc068854e8013038c023800900a2030c05c801f002d002600480c3008e007e071812901a64ee40244009804200d402380dd0036009c005801f0052002463c8be900ba26fc615849d182d002607180210052007c00580dd0196034c00b80370012015c02ec3890ad5015e718810f1c2d00de07180cb01a6006c22a9413006e031c6aa4037804e011c1ff92710302021406580650cce0a5c16e402f810a00bc01340298042038c02380dd003e00dc0058035090a006c0138c771de23b2468080cb0052067418380d3212e38bc00b885707fe1154938849d11ce0214af894130302024c37483190e59007e01a80470036007c63b817702ae031200fc021008e037401a8057112a065c23d88b5020e002c013801f01be316a00fc47b0bc21634184875f003e30ac1ff836113ae449460b828126f644b497d8c06803f055c00f912c80af31e47788ecb02ae0e24718403581ba00d2024c1c101c600840078089021614a4384956e806b01240238027001e00d45e98ef1022a38c41c48eca806b011c013800f006a045404680572a9a2dd437181752c8601745a34057804e36dcb2186e302ea017465e403580ae118c01380470032003c5e8813b1c5e128c01a81650955015e00d843d008e009c2e485e50dc605d402e8d012daa590c6f5404981c6006c007804900e2118c03c80d90f9e57c42e485e510ae21745e889110fde015c3c99507028501e6023800f1b562d84aa68d6900f202346ac4079804e12742cb407197a636b477880570bca575c3e787ed020e00dc08d8dec8093038c023802700a202140248ecb1de205bc2f1828b074a12ac1f28d031bda052c14894148093006c23180491d924a346c7404981c6118c04280510036011c013816f0bc6576c50284ab0f9e04ec40183e51b5635646b49537052207943a0816b0296326a023c01b003201c406e8c37008e01242f18e6127ee35d2024ce471c9235c42f293f6808f038c02380510032009c722816f0bc612ac72f8dc32c664f241778fa91be5011e07180b9090a01c404d80e30042005c013800f01861b8c0ba80490a32584c8f09171169a01e4a108413008d026e04d80e3017201c404f8049818603fc09e804900961cac03c409f8042003c36280c30f0615d4044407181c6006400780cb01a603742ce8e5f1cc22e4c2318e450bc216346f9927102ca421c6ba95f126362164364888b0a9d00be0758065281a009a00dc02100322bd401080d715fa00840078a970042006c017958100c210fc0388b09155e3474a22402f81c602e401080e3004e0374005802f00e2006c00b806100a200842318aaf1582552ca168aed212e04548dc8ad680f7008457e40718042035c57e8021001e006c013802f01ba018454b8ac1161217841c48aed07fe127422a836115c2504ca2480cf2ad21d0497f83a300f62b5a030c021163d00be01080dd163e008406b8afd01c600849dc847b116a041c11f81970016006c030802108c6009c0078a9716122abc184875f005d018607180212772002c00d810902ae167400b80511612585c576402f8042179409d8aed07fe04544eb912515ae126c570401b80422c7200cc0d70042006457e8b1d087e11740078a97075a049400d8aaf01ba2c7c63e80df1581006e0108b09140a2bf200cc021001e006c7498ba101ba3a5400c8c451342112c0058e77034a52cc4018807212e24443ff957f19a6030c071846901a604a42ce805700c207dc04f40198042038c00d80dd1d2a003c5d08e93005e380473b84552a46504c00580df003250440788cd2805f3a2c73b401b81c61174007801b17a22ecc06180b90bc216740178b33210e2d84af8960b2636216476d86c911162e1c93881650a9d00be2f0843f001e11741d680270f9e489c5b08b8704d21b8c407946510b226445ba401b81ba038c01083ef014611741d6800f0036032c06981290b3a015c0388ecb1d9210fc4008c7d02ca33a4938802f08263c0a038c0e300ae032c069859d07de11741739087014a38bc6d59271087601c2052c3ef08ba0b9c21f85e1100225d40b29271003d006e051816d0186038c02b8f1307de11741d6800f01a61674a61801b10b202940538c5b0ef655346c7880f1c2d029e07180d30b3a015c1f78f132986216c3ff81f50336065c42c909f08ba20040b2800f075a006c2f08a051d1655a45f48c2b0e82155411f8f1f254e3f4a052cecb140a31e2051c021075a003c00580dd0efe268417b81191fc210fc1f781a101461b4c4168eca81470084071800b001e0eb406e811903420fbc17b89a10196034c2ce94db10b61ffc0f981651d9649c47888e3080f303942bd8078814301e48af8166813f563c0e1403b822600ea049cd7f1b5626fc6ac40858d5a) (ReplayFast.packedGroup 5 0xc40029251001e00b400f8c7300863bac9e485950d920572007c001221605b4002800f1bd61f6460b8d1328be16546ac400f804258d40cb847524a205b401c800b000a003c7658ef11a9e3c448488e30801f0084083816d0016018c2ce80050bea2684ac686ef122e24643e58839066a19ec2b8854302c1000e0048063002e003c88580510af6477c001400f8042018c00b80310af61a8404480832ade271c0258166800f001c09480df00c615ec350800f006a493487d94d70131001e00080f7003a001c84380df00c633a400b85f71766363c0ce80731cee01a492690fb1f3600dc78040078002007407b80150b3a001c06f8b470022334c01a8009000203dc06f8b4719fe421c64d8d010712027465e89db24e2060402340118a8a24d406a8d011a063c441a78cbd211e331a003c01d00021674003819d0bee151407b81550ff6004c00884b707f215c41c1889b103245441478e928023038c2ce822f0a56041c80d80108027000403495312499004600080f700d6058403a802a800f002400080f700362e845e58461210e2d8404e8bd08003018c01080011611000e097819f233e0282000c009000e12140618001002e000c2be803280070004001800f8042005c01880c3004e15ec35081412ade0252001c007090a00d2000c02100622a5c01080e5161e006400080870bee001c2a2859d033a454440988170f96246c2b884b7025e0edc030400181c6008400c80e5161e00c400380010a56130c27881630d92009c0158f9b00062d1c02c8a98800700840294001804200640178fe1241203945878005006259f4008800f026e465c0e88027000600fc27f807700020a1c2b68f9a801f008409786e9020e0014003806d00ee000400789b322a22b02008c0210022130c8cb8012805f002401080e5162e1e5c02f84f702b100660108031152e00840728b0f0032065c0d0889515e9006601080e5161e006401080df006216740038485155e022c04b8125094e04fc07f4019804200248858007090a12cc07f8163019e04043648ad720a6023a003c021005e2bf406a8021000a2b340318b1f163a001c58793b9158200640a48aae800f0024010859515ae001c54b8b170bea00f4560819d13964e2c570403d8012008458b92512216041c1668ae0805f00bc03d802101aa2c7a017c02115fa1e3402a8091000e00bc0108007152e015403f878d0122030c01e84bf0af6040c7d7403d8042001c54b805500fe2b04b52812e805f00bc2c3803c805f00848e1810b005e43f202ac0210f1a58d409a8051818615f403140498d92058a023c0c31309010e00481ca807f174c02a403d8186))) (q (q (ReplayFast.packedGroup 3 0x129c6e180670e8203fc138813e801b0024761802d18e63a342568de8800b002403180310b3a00145e58cff1d8631cc74685450082576a002c063006216740028b3318b631145f485451e2605541544005800a0034674816f00b606142538048801b003473b80171d2500362fb804f20fe0032002cba1168e2f4401195a880030084000800302da002c00280070072035400780110026316c63c8bf717d2548cac88c372716305a009c0210072002c031859d000a004c00a8ecb1de2005e2a281550241005601d81491d91004e0008d0119120094a2f8595193500460048cff1d8631cc01d8eec801f0024010816d00c6) (ReplayFast.packedGroup 2 0x3e010800b000a442c0078e771baa10f44c8885902623b22007c02100c600c40058005001e2e840d28011288a3a4a008c06300622e842f18807111a0134253816327aa3a4a007c0210bc6002c0318031087a003c255899102de21640988bd0801f10f42f1910b00c600c45ba828b012e00a4b2e804507ca)) (q (ReplayFast.packedGroup 1 0xc4001816d00160004002910b001a003c62d8c45182e117c0048483248631dc19785e1263612cc02440098012305c03e8c79020e17d4131841f1175) (ReplayFast.packedGroup 0 0x30c010800700c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39509 : (runProg 6 (evenMask 217) (s39509,get4 s39509 0) p39509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h24 h60 h64 h80 h88 h102 h103 h104 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s39509 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R (R Z7468 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z600,Z4425,Z600,Z600⟩,⟨Z1442,(R Z5095 u106 106),Z1442,Z1442⟩,⟨(R u109 Z2412 109),(R (R Z5605 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z141,Z3689,Z141,Z141⟩,⟨Z936,(R Z4730 u126 126),Z936,Z936⟩,⟨(R u93 Z1594 93),Z5195,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2600,(R (R Z5740 u60 60) u124 124),Z2600,Z2600⟩⟩,⟨⟨(R u102 Z292 102),Z3868,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1102,(R Z4861 u106 106),Z1102,Z1102⟩,⟨Z1860,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1860,Z1860⟩,⟨(R u103 Z2819 103),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z491,(R Z4162 u106 106),Z491,Z491⟩,⟨Z1323,Z4985,Z1323,Z1323⟩,⟨Z2224,(R Z5462 u126 126),Z2224,Z2224⟩,⟨(R Z3049 u124 124),(R (R Z7195 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,Z7546,(R u65 Z28 65)⟩,⟨(R Z696 u13 13),Z4515,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1473 29),Z5117,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2502 49),(R Z5641 u126 126),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z178,Z3733,Z178,Z178⟩,⟨Z983,Z4754,Z983,Z983⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5223,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2660,(R (R Z5776 u60 60) u124 124),Z2660,Z2660⟩⟩,⟨⟨(R u103 Z333 103),Z3980,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1144 u88 88),(R Z4903 u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z5366 u106 106),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u40 Z2852 40),Z6812,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z522,Z4206,Z522,Z522⟩,⟨Z1354,(R (R Z5009 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2244,(R Z5501 u126 126),Z2244,Z2244⟩,⟨(R u128 Z3299 128),(R (R Z7301 u16 16) u80 80),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R (R Z7639 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R (R Z774 u77 77) u80 80),(R Z4584 u126 126),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),Z5142,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2520 113),(R Z5688 u106 106),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1010 u24 24),(R (R Z4781 u60 60) u124 124),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z1797 103),Z5246,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2708 113),(R Z5846 u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u40 Z366 40),Z4045,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1191,(R Z4930 u106 106),Z1191,Z1191⟩,⟨(R u40 (R Z2055 u39 39) 40),Z5408,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨Z2946,Z6851,Z2946,Z2946⟩⟩,⟨⟨Z550,(R Z4246 u126 126),Z550,Z550⟩,⟨Z1383,Z5046,Z1383,Z1383⟩,⟨(R (R Z2291 u106 106) u124 124),Z5527,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3326,(R (R Z7402 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R (R Z7671 u24 24) u88 88),(R u1 Z99 1)⟩,⟨Z901,(R (R Z4697 u60 60) u124 124),Z901,Z901⟩,⟨(R u29 Z1556 29),Z5178,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),(R (R Z5706 u60 60) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3823,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1042,(R (R Z4823 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u40 Z1830 40),Z5276,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2773,(R Z5862 u126 126),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z452 65),(R Z4114 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1281 93),(R (R Z4963 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2192,(R Z5436 u106 106),Z2192,Z2192⟩,⟨Z3011,(R (R Z7056 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z569,Z4353,Z569,Z569⟩,⟨Z1411,Z5063,Z1411,Z1411⟩,⟨(R u45 Z2335 45),Z5576,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3380,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3455,(R (R Z7489 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z607,(R (R Z4457 u60 60) u124 124),Z607,Z607⟩,⟨Z1450,(R Z5100 u126 126),Z1450,Z1450⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5613,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z161,Z3707,Z161,Z161⟩,⟨Z954,Z4736,Z954,Z954⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5205 u60 60) u124 124),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2605 113),(R Z5745 u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z302,Z3876,Z302,Z302⟩,⟨(R Z1117 u24 24),(R (R (R Z4886 u60 60) u106 106) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1867 u104 104),Z5322,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u103 Z2823 103),(R (R Z6786 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z502,Z4176,Z502,Z502⟩,⟨Z1330,(R Z4989 u126 126),Z1330,Z1330⟩,⟨Z2231,(R Z5488 u106 106),Z2231,Z2231⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7228 u24 24) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,(R (R Z7568 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R (R Z720 u77 77) u80 80),Z4536,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1484 93),Z5123,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),(R (R Z5647 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3741,Z182,Z182⟩,⟨Z988,(R Z4761 u106 106),Z988,Z988⟩,⟨Z1726,(R (R Z5232 u60 60) u124 124),Z1726,Z1726⟩,⟨Z2667,(R (R Z5783 u60 60) u124 124),Z2667,Z2667⟩⟩,⟨⟨Z340,Z4002,Z340,Z340⟩,⟨Z1148,Z4910,Z1148,Z1148⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z5376,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R u128 Z2871 128),(R (R Z6822 u24 24) u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z530,(R Z4226 u106 106),Z530,Z530⟩,⟨Z1358,Z5016,Z1358,Z1358⟩,⟨Z2251,Z5505,Z2251,Z2251⟩,⟨(R u128 (R (R Z3312 u124 124) u126 126) 128),(R (R Z7320 u24 24) u88 88),(R u128 (R (R Z3312 u124 124) u126 126) 128),(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,(R (R Z7645 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4663 u60 60) u106 106) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),Z5147,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2525 49),(R Z5692 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1024,Z4788,Z1024,Z1024⟩,⟨(R u103 Z1809 103),(R Z5256 u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2734,(R (R (R (R Z5850 u60 60) u106 106) u124 124) u126 126),Z2734,Z2734⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4054,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1196 u88 88),(R Z4935 u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5412 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2964,Z6864,Z2964,Z2964⟩⟩,⟨⟨Z556,Z4252,Z556,Z556⟩,⟨Z1395,Z5050,Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z5537,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3331,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R (R Z7679 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z920,(R Z4702 u126 126),Z920,Z920⟩,⟨(R u29 Z1566 29),Z5182,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2557 113),Z5713,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3830,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u29 Z1056 29),(R Z4831 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1834,(R (R (R Z5295 u60 60) u106 106) u124 124),Z1834,Z1834⟩,⟨Z2787,(R Z5868 u126 126),Z2787,Z2787⟩⟩,⟨⟨Z466,Z4119,Z466,Z466⟩,⟨(R u93 Z1293 93),Z4968,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,(R (R Z5440 u60 60) u124 124),Z2199,Z2199⟩,⟨Z3018,(R (R Z7079 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z580,(R (R Z4360 u60 60) u124 124),Z580,Z580⟩,⟨Z1415,(R (R Z5070 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u109 Z2359 109),(R (R Z5581 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3390,(R (R Z7439 u16 16) u80 80),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,Z7498,(R u65 Z20 65)⟩,⟨(R Z614 u80 80),Z4466,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1461 u124 124),Z5109,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u40 Z2440 40),(R Z5632 u106 106),(R u40 Z2440 40),(R u40 Z2440 40)⟩⟩,⟨⟨Z166,Z3715,Z166,Z166⟩,⟨Z967,Z4740,Z967,Z967⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5211,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2615 113),Z5749,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z317,Z3880,Z317,Z317⟩,⟨Z1127,(R Z4892 u126 126),Z1127,Z1127⟩,⟨(R u102 Z1967 102),Z5335,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2831,Z6793,Z2831,Z2831⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4180 u60 60) u124 124),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1336,Z4997,Z1336,Z1336⟩,⟨Z2236,(R (R Z5492 u106 106) u126 126),Z2236,Z2236⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7233 u24 24) u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3530,(R (R Z7576 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R (R Z745 u13 13) u16 16),(R Z4545 u126 126),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),Z5128,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),(R (R Z5651 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z186,Z3760,Z186,Z186⟩,⟨Z993,(R Z4766 u126 126),Z993,Z993⟩,⟨(R u102 Z1750 102),Z5236,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2676 u124 124),(R Z5838 u106 106),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4023 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1169 u24 24),Z4916,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z5397 u106 106),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u49 Z2902 49),Z6833,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z541,Z4230,Z541,Z541⟩,⟨Z1369,(R Z5038 u106 106),Z1369,Z1369⟩,⟨Z2260,Z5510,Z2260,Z2260⟩,⟨(R u128 (R (R Z3316 u124 124) u126 126) 128),(R (R Z7338 u24 24) u88 88),(R u128 (R (R Z3316 u124 124) u126 126) 128),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R (R Z7649 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4670 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1529 93),(R Z5155 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2529 49),Z5697,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z249,Z3810,Z249,Z249⟩,⟨Z1031,Z4801,Z1031,Z1031⟩,⟨Z1821,Z5264,Z1821,Z1821⟩,⟨Z2749,(R (R Z5854 u60 60) u124 124),Z2749,Z2749⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4070,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1200,(R (R Z4949 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2151,(R Z5417 u126 126),Z2151,Z2151⟩,⟨(R Z2970 u60 60),(R (R Z6932 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z560,Z4295,Z560,Z560⟩,⟨Z1402,(R (R (R Z5054 u60 60) u124 124) u126 126),Z1402,Z1402⟩,⟨(R u109 Z2313 109),(R Z5566 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,Z7738,(R u65 Z117 65)⟩,⟨Z924,(R (R Z4712 u60 60) u124 124),Z924,Z924⟩,⟨(R u93 Z1580 93),Z5186,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),(R Z5732 u106 106),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z284,Z3850,Z284,Z284⟩,⟨(R u93 Z1076 93),Z4837,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,Z5299,Z1846,Z1846⟩,⟨Z2802,(R (R (R Z5872 u60 60) u124 124) u126 126),Z2802,Z2802⟩⟩,⟨⟨Z473,Z4126,Z473,Z473⟩,⟨Z1309,Z4974,Z1309,Z1309⟩,⟨Z2211,(R Z5447 u106 106),Z2211,Z2211⟩,⟨Z3038,(R (R Z7116 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨(R Z587 u16 16),Z4382,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1421,Z5077,Z1421,Z1421⟩,⟨(R u45 Z2385 45),Z5593,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3412,(R (R Z7446 u16 16) u80 80),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R (R Z7507 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R (R Z692 u13 13) u16 16),(R (R Z4502 u60 60) u124 124),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R Z1465 u124 124),(R Z5113 u126 126),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z5636 u106 106) u126 126),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z174,Z3722,Z174,Z174⟩,⟨Z971,(R Z4749 u126 126),Z971,Z971⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5217,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2649 u60 60),(R Z5770 u106 106),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z329,Z3884,Z329,Z329⟩,⟨Z1140,(R Z4899 u126 126),Z1140,Z1140⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z5347,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨Z2840,Z6803,Z2840,Z2840⟩⟩,⟨⟨Z513,Z4190,Z513,Z513⟩,⟨Z1347,(R Z5005 u106 106),Z1347,Z1347⟩,⟨Z2240,(R (R Z5496 u60 60) u124 124),Z2240,Z2240⟩,⟨(R u128 Z3244 128),Z7281,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3540,(R (R Z7633 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R Z750 u13 13),(R (R Z4577 u60 60) u124 124),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1501 29),(R Z5136 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),(R (R Z5660 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z190,Z3765,Z190,Z190⟩,⟨Z1003,Z4771,Z1003,Z1003⟩,⟨Z1785,Z5242,Z1785,Z1785⟩,⟨(R Z2680 u124 124),(R Z5842 u106 106),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z353,(R (R Z4038 u60 60) u124 124),Z353,Z353⟩,⟨(R Z1173 u24 24),Z4922,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u40 Z2050 40),(R (R Z5401 u106 106) u126 126),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2933 113),Z6845,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z545,(R (R Z4241 u60 60) u124 124),Z545,Z545⟩,⟨Z1376,Z5042,Z1376,Z1376⟩,⟨Z2275,(R Z5519 u126 126),Z2275,Z2275⟩,⟨Z3320,(R (R Z7398 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z87,Z3615,(R (R Z7656 u24 24) u88 88),Z87⟩,⟨Z894,(R (R Z4683 u60 60) u124 124),Z894,Z894⟩,⟨(R Z1552 u126 126),(R Z5174 u106 106),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2549 113),Z5701,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z261,Z3818,Z261,Z261⟩,⟨(R Z1038 u88 88),Z4812,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 Z1825 40),(R Z5270 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u102 Z2763 102),(R Z5858 u126 126),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u65 Z440 65),Z4107,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1261 29),(R Z4959 u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2158,(R (R Z5428 u60 60) u124 124),Z2158,Z2158⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z6941 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z564,Z4326,Z564,Z564⟩,⟨Z1407,Z5058,Z1407,Z1407⟩,⟨Z2329,(R Z5571 u106 106),Z2329,Z2329⟩,⟨Z3357,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,Z7776,(R u65 Z127 65)⟩,⟨Z931,(R (R (R Z4724 u60 60) u124 124) u126 126),Z931,Z931⟩,⟨(R u93 Z1590 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),(R (R Z5736 u106 106) u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3856,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1088 93),Z4848,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1853,(R (R Z5304 u60 60) u124 124),Z1853,Z1853⟩,⟨(R Z2812 u39 39),(R (R Z6764 u16 16) u80 80),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z478,Z4142,Z478,Z478⟩,⟨Z1316,Z4978,Z1316,Z1316⟩,⟨Z2219,Z5454,Z2219,Z2219⟩,⟨Z3044,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z3044,Z3044⟩⟩,⟨⟨Z593,(R (R Z4411 u60 60) u124 124),Z593,Z593⟩,⟨Z1430,(R Z5086 u126 126),Z1430,Z1430⟩,⟨(R u45 Z2398 45),(R Z5601 u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3430,(R (R Z7455 u16 16) u80 80),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R (R Z7469 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z601,Z4429,Z601,Z601⟩,⟨Z1444,Z5096,Z1444,Z1444⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5606 u126 126),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z158,Z3690,Z158,Z158⟩,⟨Z941,(R Z4731 u126 126),Z941,Z941⟩,⟨(R u93 Z1595 93),Z5197,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2602 113),(R Z5741 u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3873,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1105,(R (R Z4865 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1864,(R (R Z5311 u60 60) u124 124),Z1864,Z1864⟩,⟨Z2820,(R (R Z6782 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z496,Z4167,Z496,Z496⟩,⟨Z1327,Z4986,Z1327,Z1327⟩,⟨Z2225,(R Z5466 u106 106),Z2225,Z2225⟩,⟨(R Z3050 u124 124),(R (R Z7197 u16 16) u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,Z7549,(R u65 Z29 65)⟩,⟨Z714,(R Z4527 u106 106),Z714,Z714⟩,⟨(R u29 Z1474 29),(R Z5120 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2505 49),Z5642,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z179,Z3735,Z179,Z179⟩,⟨Z984,Z4755,Z984,Z984⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5228 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2661,(R (R Z5780 u60 60) u124 124),Z2661,Z2661⟩⟩,⟨⟨Z334,Z3982,Z334,Z334⟩,⟨(R Z1145 u88 88),Z4904,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2021 103),Z5368,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6815,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z524,Z4210,Z524,Z524⟩,⟨Z1355,(R Z5010 u126 126),Z1355,Z1355⟩,⟨Z2246,Z5502,Z2246,Z2246⟩,⟨(R u128 Z3300 128),(R (R Z7302 u16 16) u80 80),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨Z61,Z3566,(R (R Z7640 u24 24) u88 88),Z61⟩,⟨(R Z776 u77 77),(R Z4659 u106 106),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1506 29),Z5143,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2521 113),(R Z5689 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1017,(R Z4782 u126 126),Z1017,Z1017⟩,⟨(R u103 Z1798 103),(R Z5251 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2714 113),(R (R (R Z5847 u60 60) u106 106) u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4046,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1193,Z4932,Z1193,Z1193⟩,⟨Z2083,(R (R Z5409 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2952,Z6853,Z2952,Z2952⟩⟩,⟨⟨Z551,(R Z4247 u126 126),Z551,Z551⟩,⟨Z1388,Z5047,Z1388,Z1388⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5529 u60 60) u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3327,(R (R Z7404 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R (R Z7673 u24 24) u88 88),(R u1 Z100 1)⟩,⟨Z906,(R (R Z4698 u60 60) u124 124),Z906,Z906⟩,⟨(R u29 Z1557 29),Z5179,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2554 113),(R Z5707 u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3824,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u29 Z1044 29),(R Z4824 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1831 40),(R Z5292 u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u102 Z2776 102),(R (R Z5863 u60 60) u124 124),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4115 u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1286 93),(R Z4964 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2193,Z5437,Z2193,Z2193⟩,⟨Z3012,(R (R Z7068 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z573,Z4355,Z573,Z573⟩,⟨Z1412,(R Z5066 u106 106),Z1412,Z1412⟩,⟨(R u45 Z2336 45),(R (R Z5578 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3382,(R (R Z7435 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3456,Z7490,(R u1 Z16 1)⟩,⟨Z611,(R (R Z4458 u60 60) u124 124),Z611,Z611⟩,⟨Z1451,Z5101,Z1451,Z1451⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5614 u60 60) u124 124),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z163,Z3708,Z163,Z163⟩,⟨Z955,Z4737,Z955,Z955⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5206 u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),Z5746,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z305,Z3877,Z305,Z305⟩,⟨(R Z1118 u24 24),(R (R Z4887 u106 106) u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1869 u104 104),(R Z5325 u126 126),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u103 Z2827 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z506,(R (R Z4177 u60 60) u124 124),Z506,Z506⟩,⟨Z1332,Z4990,Z1332,Z1332⟩,⟨Z2232,(R Z5489 u106 106),Z2232,Z2232⟩,⟨(R Z3183 u61 61),(R (R Z7229 u24 24) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,(R (R Z7571 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R (R Z721 u77 77) u80 80),(R (R Z4541 u60 60) u124 124),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),(R Z5648 u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z183,Z3756,Z183,Z183⟩,⟨Z989,Z4762,Z989,Z989⟩,⟨(R Z1733 u38 38),(R Z5233 u126 126),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2670,(R (R (R Z5786 u60 60) u124 124) u126 126),Z2670,Z2670⟩⟩,⟨⟨(R u103 Z341 103),Z4006,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1160,Z4911,Z1160,Z1160⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5377,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R u128 Z2877 128),(R (R Z6823 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z531,(R Z4227 u106 106),Z531,Z531⟩,⟨Z1359,Z5017,Z1359,Z1359⟩,⟨Z2253,(R (R (R Z5506 u60 60) u124 124) u126 126),Z2253,Z2253⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),(R (R Z7332 u24 24) u88 88),(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R (R Z7646 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4664 u60 60) u106 106) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1510 29),(R Z5150 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2526 49),Z5693,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3795,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1025,(R Z4792 u106 106),Z1025,Z1025⟩,⟨Z1815,Z5257,Z1815,Z1815⟩,⟨Z2736,(R (R (R Z5851 u60 60) u106 106) u124 124),Z2736,Z2736⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4062,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1197 u88 88),Z4936,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),Z5414,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,Z6869,Z2965,Z2965⟩⟩,⟨⟨Z557,Z4254,Z557,Z557⟩,⟨Z1396,(R (R Z5051 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u45 Z2298 45),(R (R Z5539 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,(R (R Z7412 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z113,Z3637,(R (R Z7685 u24 24) u88 88),Z113⟩,⟨Z921,Z4708,Z921,Z921⟩,⟨(R u29 Z1567 29),Z5183,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2558 113),(R (R Z5714 u60 60) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z281,Z3845,Z281,Z281⟩,⟨(R u29 Z1057 29),Z4834,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u40 Z1835 40),(R (R Z5296 u106 106) u126 126),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2791,(R (R (R Z5869 u60 60) u124 124) u126 126),Z2791,Z2791⟩⟩,⟨⟨Z470,Z4120,Z470,Z470⟩,⟨(R u93 Z1299 93),Z4969,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2205,(R Z5441 u126 126),Z2205,Z2205⟩,⟨(R Z3021 u60 60),(R (R Z7112 u24 24) u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z581,Z4374,Z581,Z581⟩,⟨Z1416,(R Z5071 u126 126),Z1416,Z1416⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R (R Z5584 u60 60) u124 124) u126 126),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3392,(R (R Z7440 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R (R Z7501 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R Z616 u80 80),Z4469,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1462 u124 124),Z5110,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5633 u106 106),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z167,Z3716,Z167,Z167⟩,⟨Z968,(R Z4744 u106 106),Z968,Z968⟩,⟨(R u128 Z1639 128),Z5212,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2616 113),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3881,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1128,Z4893,Z1128,Z1128⟩,⟨(R u102 Z1968 102),(R (R Z5337 u60 60) u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u103 Z2832 103),Z6795,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4184 u126 126),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1341,(R (R Z4999 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2237,(R Z5493 u106 106),Z2237,Z2237⟩,⟨(R (R Z3235 u61 61) u64 64),Z7245,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,Z7582,(R u1 Z38 1)⟩,⟨(R (R Z746 u13 13) u16 16),(R Z4547 u126 126),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),Z5132,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),(R Z5652 u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z187,Z3762,Z187,Z187⟩,⟨Z997,Z4767,Z997,Z997⟩,⟨(R u102 Z1751 102),Z5237,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2677,(R Z5839 u106 106),Z2677,Z2677⟩⟩,⟨⟨(R u103 Z345 103),Z4028,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1170 u24 24),(R (R Z4918 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u40 Z2047 40),(R Z5398 u106 106),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u49 Z2913 49),Z6841,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z542,Z4231,Z542,Z542⟩,⟨Z1370,(R (R (R Z5039 u60 60) u106 106) u124 124),Z1370,Z1370⟩,⟨(R Z2266 u60 60),(R Z5514 u106 106),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3317,(R (R Z7340 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R (R Z7653 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4671 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),Z5156,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),Z5698,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z255,Z3811,Z255,Z255⟩,⟨Z1035,(R Z4806 u106 106),Z1035,Z1035⟩,⟨Z1822,(R (R Z5265 u60 60) u124 124),Z1822,Z1822⟩,⟨Z2752,(R Z5855 u126 126),Z2752,Z2752⟩⟩,⟨⟨(R u1 Z408 1),Z4074,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,Z4952,Z1254,Z1254⟩,⟨Z2152,(R Z5424 u106 106),Z2152,Z2152⟩,⟨Z2971,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z2971,Z2971⟩⟩,⟨⟨Z561,(R (R Z4302 u60 60) u124 124),Z561,Z561⟩,⟨Z1403,(R (R Z5055 u60 60) u124 124),Z1403,Z1403⟩,⟨(R u109 Z2314 109),(R Z5567 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3347,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,Z7748,(R u65 Z118 65)⟩,⟨Z926,(R Z4716 u126 126),Z926,Z926⟩,⟨(R u93 Z1581 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),(R Z5733 u106 106),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z285,Z3852,Z285,Z285⟩,⟨(R u93 Z1077 93),(R Z4842 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R (R Z5300 u60 60) u124 124),Z1847,Z1847⟩,⟨Z2805,(R (R Z6736 u24 24) u88 88),Z2805,Z2805⟩⟩,⟨⟨Z475,Z4132,Z475,Z475⟩,⟨Z1310,Z4975,Z1310,Z1310⟩,⟨Z2212,Z5449,Z2212,Z2212⟩,⟨Z3041,(R (R Z7173 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R Z588 u16 16),Z4398,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1424,Z5082,Z1424,Z1424⟩,⟨(R u45 Z2386 45),(R (R Z5595 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3417,(R (R Z7447 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R (R Z7509 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R (R Z693 u13 13) u16 16),(R (R Z4503 u60 60) u124 124),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1468 29),Z5114,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),(R Z5637 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z175,Z3724,Z175,Z175⟩,⟨Z979,Z4750,Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5219 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2651,(R (R (R Z5771 u60 60) u106 106) u124 124),Z2651,Z2651⟩⟩,⟨⟨(R u103 Z330 103),Z3885,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1141,Z4900,Z1141,Z1141⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R Z5349 u60 60) u124 124),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨Z2841,(R (R Z6806 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z518,Z4198,Z518,Z518⟩,⟨Z1348,Z5006,Z1348,Z1348⟩,⟨Z2241,(R Z5497 u126 126),Z2241,Z2241⟩,⟨(R u128 Z3246 128),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3542,(R (R Z7636 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R (R Z771 u77 77) u80 80),(R (R Z4578 u60 60) u124 124),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1502 29),Z5137,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),Z5667,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z191,Z3767,Z191,Z191⟩,⟨Z1004,Z4773,Z1004,Z1004⟩,⟨(R Z1788 u39 39),Z5243,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2682 49),(R Z5843 u106 106),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,(R (R Z4039 u60 60) u124 124),Z354,Z354⟩,⟨Z1186,Z4924,Z1186,Z1186⟩,⟨(R u40 (R (R Z2051 u38 38) u39 39) 40),(R Z5402 u106 106),(R u40 (R (R Z2051 u38 38) u39 39) 40),(R u40 (R (R Z2051 u38 38) u39 39) 40)⟩,⟨(R u113 Z2934 113),Z6846,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z546,(R (R Z4242 u60 60) u124 124),Z546,Z546⟩,⟨Z1380,Z5043,Z1380,Z1380⟩,⟨Z2277,Z5520,Z2277,Z2277⟩,⟨Z3321,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R (R Z7657 u24 24) u88 88),Z88⟩,⟨Z895,(R (R Z4684 u60 60) u124 124),Z895,Z895⟩,⟨Z1553,(R (R (R Z5175 u60 60) u106 106) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2550 113),(R (R Z5702 u60 60) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z264,Z3820,Z264,Z264⟩,⟨Z1039,Z4814,Z1039,Z1039⟩,⟨Z1827,Z5272,Z1827,Z1827⟩,⟨Z2764,Z5859,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4110 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1266 29),Z4960,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2159,(R Z5429 u126 126),Z2159,Z2159⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z6943 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z565,Z4331,Z565,Z565⟩,⟨Z1408,Z5060,Z1408,Z1408⟩,⟨(R u45 Z2330 45),Z5572,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,Z7782,(R u65 Z128 65)⟩,⟨Z932,(R (R Z4726 u60 60) u124 124),Z932,Z932⟩,⟨(R u93 Z1591 93),(R Z5192 u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2589 49),(R Z5737 u106 106),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3857,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1091,(R Z4852 u106 106),Z1091,Z1091⟩,⟨Z1854,(R Z5305 u126 126),Z1854,Z1854⟩,⟨Z2815,(R (R Z6767 u24 24) u88 88),Z2815,Z2815⟩⟩,⟨⟨Z483,Z4146,Z483,Z483⟩,⟨Z1317,Z4980,Z1317,Z1317⟩,⟨Z2220,(R Z5457 u106 106),Z2220,Z2220⟩,⟨(R Z3046 u124 124),(R (R Z7191 u16 16) u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z594,(R Z4414 u126 126),Z594,Z594⟩,⟨(R Z1437 u60 60),Z5087,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2409 109),Z5602,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3432,(R (R Z7456 u16 16) u80 80),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3452,(R (R Z7470 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z605,(R Z4442 u106 106),Z605,Z605⟩,⟨Z1445,Z5098,Z1445,Z1445⟩,⟨(R u109 Z2420 109),Z5607,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z159,Z3691,Z159,Z159⟩,⟨Z943,(R Z4732 u126 126),Z943,Z943⟩,⟨Z1606,Z5198,Z1606,Z1606⟩,⟨(R u113 Z2603 113),Z5742,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,Z3874,Z294,Z294⟩,⟨Z1114,(R Z4866 u126 126),Z1114,Z1114⟩,⟨(R Z1865 u104 104),(R Z5312 u126 126),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u103 Z2821 103),(R (R Z6783 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z497,Z4170,Z497,Z497⟩,⟨Z1328,Z4987,Z1328,Z1328⟩,⟨Z2229,(R (R Z5470 u60 60) u124 124),Z2229,Z2229⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7199 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,Z7554,(R u65 Z30 65)⟩,⟨(R (R Z718 u77 77) u80 80),Z4531,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1477 29),Z5121,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),(R (R Z5644 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z180,Z3737,Z180,Z180⟩,⟨Z985,Z4756,Z985,Z985⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5229,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,(R Z5781 u126 126),Z2664,Z2664⟩⟩,⟨⟨(R u103 Z335 103),Z3990,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1146,Z4907,Z1146,Z1146⟩,⟨(R u103 Z2022 103),(R (R Z5370 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2867,(R (R Z6818 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z525,Z4211,Z525,Z525⟩,⟨Z1356,Z5011,Z1356,Z1356⟩,⟨Z2247,(R (R Z5503 u60 60) u124 124),Z2247,Z2247⟩,⟨(R u128 Z3310 128),(R (R Z7304 u16 16) u80 80),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R (R Z7641 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z830,(R (R (R Z4661 u60 60) u106 106) u124 124),Z830,Z830⟩,⟨(R u29 Z1507 29),(R (R Z5145 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z5690 u60 60) u106 106) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3787,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1019,Z4783,Z1019,Z1019⟩,⟨Z1800,Z5253,Z1800,Z1800⟩,⟨(R u113 Z2720 113),(R (R Z5848 u106 106) u126 126),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z380,Z4048,Z380,Z380⟩,⟨Z1194,Z4933,Z1194,Z1194⟩,⟨(R u45 Z2084 45),(R Z5410 u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2953,Z6854,Z2953,Z2953⟩⟩,⟨⟨Z554,(R Z4248 u126 126),Z554,Z554⟩,⟨Z1389,(R (R Z5048 u60 60) u124 124),Z1389,Z1389⟩,⟨(R Z2293 u124 124),Z5531,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3328,(R (R Z7405 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,(R (R Z7674 u24 24) u88 88),(R u1 Z101 1)⟩,⟨Z907,(R (R Z4699 u60 60) u124 124),Z907,Z907⟩,⟨(R u29 Z1564 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),(R Z5710 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z275,Z3825,Z275,Z275⟩,⟨(R u29 Z1050 29),Z4825,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1832,(R Z5293 u106 106),Z1832,Z1832⟩,⟨(R u102 Z2779 102),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z459,(R Z4116 u126 126),Z459,Z459⟩,⟨(R u93 Z1287 93),Z4965,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2197,Z5438,Z2197,Z2197⟩,⟨Z3016,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z3016,Z3016⟩⟩,⟨⟨Z575,(R (R Z4358 u60 60) u124 124),Z575,Z575⟩,⟨Z1413,Z5067,Z1413,Z1413⟩,⟨(R u45 Z2339 45),(R Z5579 u126 126),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3384,(R (R Z7437 u16 16) u80 80),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,Z7494,(R u1 Z18 1)⟩,⟨(R Z612 u80 80),(R (R Z4459 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1453,Z5102,Z1453,Z1453⟩,⟨(R u109 Z2424 109),(R Z5615 u126 126),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z164,Z3710,Z164,Z164⟩,⟨Z957,Z4738,Z957,Z957⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5207,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2613 113),(R (R Z5747 u60 60) u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z308,Z3878,Z308,Z308⟩,⟨(R Z1119 u24 24),(R Z4888 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1870 u104 104),Z5326,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u103 Z2829 103),(R (R Z6788 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4178 u60 60) u124 124),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1333,(R Z4995 u106 106),Z1333,Z1333⟩,⟨Z2234,(R Z5490 u106 106),Z2234,Z2234⟩,⟨Z3211,(R (R Z7231 u24 24) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3527,(R (R Z7572 u24 24) u88 88),Z35⟩,⟨(R Z722 u77 77),(R (R Z4542 u60 60) u124 124),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1486 93),(R Z5125 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),Z5649,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z184,Z3758,Z184,Z184⟩,⟨Z991,Z4764,Z991,Z991⟩,⟨(R Z1735 u38 38),Z5234,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2673,(R (R Z5787 u60 60) u124 124),Z2673,Z2673⟩⟩,⟨⟨(R u103 Z342 103),Z4007,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1161,(R Z4914 u106 106),Z1161,Z1161⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z5378,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6825 u24 24) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z536,(R Z4228 u106 106),Z536,Z536⟩,⟨Z1360,(R (R Z5018 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2255,(R (R Z5507 u60 60) u124 124),Z2255,Z2255⟩,⟨(R u128 (R Z3314 u126 126) 128),(R (R Z7333 u24 24) u88 88),(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R (R Z7647 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4666 u106 106) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1527 93),Z5152,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2527 49),(R (R Z5695 u60 60) u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z3799,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1029,(R (R Z4796 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1818,(R Z5261 u106 106),Z1818,Z1818⟩,⟨Z2743,(R (R Z5852 u106 106) u126 126),Z2743,Z2743⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4066,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R Z1198 u88 88),Z4942,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2133 u106 106),(R (R (R Z5415 u60 60) u124 124) u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2966,Z6871,Z2966,Z2966⟩⟩,⟨⟨Z558,Z4266,Z558,Z558⟩,⟨Z1400,(R Z5052 u126 126),Z1400,Z1400⟩,⟨(R u45 Z2302 45),(R Z5540 u126 126),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3335,(R (R Z7416 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,Z7734,(R u65 Z115 65)⟩,⟨Z922,(R (R Z4710 u60 60) u124 124),Z922,Z922⟩,⟨(R u29 Z1568 29),(R (R Z5184 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2574,(R Z5715 u126 126),Z2574,Z2574⟩⟩,⟨⟨(R u102 Z282 102),Z3847,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1065,(R (R Z4835 u60 60) u124 124),Z1065,Z1065⟩,⟨(R u40 Z1836 40),(R Z5297 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2794,(R (R Z5870 u60 60) u124 124),Z2794,Z2794⟩⟩,⟨⟨Z471,Z4122,Z471,Z471⟩,⟨Z1304,(R Z4972 u106 106),Z1304,Z1304⟩,⟨Z2209,Z5442,Z2209,Z2209⟩,⟨(R Z3023 u60 60),(R (R Z7113 u24 24) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z585,Z4378,Z585,Z585⟩,⟨Z1418,Z5072,Z1418,Z1418⟩,⟨Z2382,(R (R Z5585 u60 60) u124 124),Z2382,Z2382⟩,⟨Z3393,(R (R Z7441 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R (R Z7505 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R Z617 u80 80),Z4470,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1463 u124 124),Z5111,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u128 Z2467 128),(R Z5634 u106 106),(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨Z172,Z3718,Z172,Z172⟩,⟨Z969,Z4747,Z969,Z969⟩,⟨(R u128 Z1645 128),(R Z5215 u106 106),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2617 113),(R (R Z5751 u60 60) u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3882,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1131,(R (R Z4895 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u102 Z1969 102),Z5339,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u103 Z2833 103),Z6799,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z511 u106 106),Z4186,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1344,Z5001,Z1344,Z1344⟩,⟨Z2238,Z5494,Z2238,Z2238⟩,⟨(R Z3237 u61 61),Z7263,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,Z7612,(R u1 Z39 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z4550,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5133,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u113 Z2514 113),(R Z5656 u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z188,Z3763,Z188,Z188⟩,⟨Z998,Z4769,Z998,Z998⟩,⟨(R Z1762 u106 106),(R Z5240 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2678 u124 124),(R (R (R Z5840 u60 60) u106 106) u124 124),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4030,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1171 u24 24),(R Z4919 u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u40 Z2048 40),(R Z5399 u106 106),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u113 Z2921 113),Z6842,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z543,Z4232,Z543,Z543⟩,⟨Z1374,(R (R Z5040 u106 106) u126 126),Z1374,Z1374⟩,⟨(R Z2268 u60 60),Z5516,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3318,(R (R Z7341 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R (R Z7654 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4680,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),(R Z5172 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2531 49),(R (R Z5699 u60 60) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z258,Z3813,Z258,Z258⟩,⟨(R Z1036 u88 88),Z4809,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1823 40),(R Z5266 u126 126),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2755 u38 38),Z5856,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4094 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1255 29),Z4953,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z5425,Z2156,Z2156⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z6935 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z562,Z4310,Z562,Z562⟩,⟨Z1404,(R Z5056 u126 126),Z1404,Z1404⟩,⟨(R u109 Z2318 109),(R (R (R Z5569 u60 60) u106 106) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,Z7754,(R u65 Z125 65)⟩,⟨Z927,(R (R (R Z4722 u60 60) u124 124) u126 126),Z927,Z927⟩,⟨(R u93 Z1582 93),(R Z5188 u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),(R Z5734 u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3854,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1082 93),(R (R Z4846 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z5302,Z1848,Z1848⟩,⟨(R Z2810 u39 39),(R (R Z6749 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z476,Z4134,Z476,Z476⟩,⟨Z1311,(R (R Z4976 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2217,(R (R Z5451 u60 60) u124 124),Z2217,Z2217⟩,⟨Z3042,(R (R Z7188 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨(R Z590 u16 16),Z4402,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1425,Z5083,Z1425,Z1425⟩,⟨(R u45 Z2394 45),(R Z5596 u126 126),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3422,(R (R Z7450 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,Z7516,(R u65 Z26 65)⟩,⟨(R (R Z694 u13 13) u16 16),(R (R Z4504 u60 60) u124 124),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1469 29),Z5115,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2495 49),Z5639,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z176,Z3725,Z176,Z176⟩,⟨Z980,Z4751,Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5220 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2653 u60 60),(R (R Z5772 u106 106) u126 126),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z331,Z3886,Z331,Z331⟩,⟨(R Z1142 u88 88),(R (R (R Z4901 u60 60) u124 124) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z5358,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R u40 Z2843 40),Z6807,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z519,Z4202,Z519,Z519⟩,⟨Z1349,Z5007,Z1349,Z1349⟩,⟨Z2242,Z5498,Z2242,Z2242⟩,⟨(R Z3263 u125 125),(R (R Z7298 u16 16) u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,(R (R Z7637 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R Z4579 u60 60) u124 124),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1503 29),Z5138,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2518 113),(R (R Z5669 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z192,Z3769,Z192,Z192⟩,⟨Z1005,(R Z4777 u106 106),Z1005,Z1005⟩,⟨Z1789,(R (R Z5244 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2688 49),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4040 u60 60) u124 124),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1187,Z4925,Z1187,Z1187⟩,⟨(R u40 (R (R Z2052 u38 38) u39 39) 40),(R (R Z5405 u60 60) u124 124),(R u40 (R (R Z2052 u38 38) u39 39) 40),(R u40 (R (R Z2052 u38 38) u39 39) 40)⟩,⟨(R u113 Z2939 113),Z6849,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z547,(R (R Z4243 u60 60) u124 124),Z547,Z547⟩,⟨Z1381,(R (R Z5044 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2286,Z5521,Z2286,Z2286⟩,⟨Z3323,(R (R Z7400 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R (R Z7667 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z896,(R Z4688 u126 126),Z896,Z896⟩,⟨(R u29 Z1554 29),(R (R Z5176 u106 106) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),Z5704,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3821,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1040 u88 88),(R Z4819 u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1828,(R (R Z5274 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u102 Z2770 102),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4111 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1267 29),Z4961,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2162,Z5432,Z2162,Z2162⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z6959 u24 24) u88 88),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z567,(R Z4341 u106 106),Z567,Z567⟩,⟨Z1409,Z5061,Z1409,Z1409⟩,⟨(R u45 Z2332 45),Z5573,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3372,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,Z7818,(R u65 Z129 65)⟩,⟨Z933,(R (R Z4727 u60 60) u124 124),Z933,Z933⟩,⟨(R u93 Z1592 93),Z5193,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),Z5738,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z290,Z3861,Z290,Z290⟩,⟨Z1095,(R (R Z4856 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1858,Z5306,Z1858,Z1858⟩,⟨(R u103 Z2816 103),(R (R Z6779 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z486,Z4152,Z486,Z486⟩,⟨Z1321,Z4981,Z1321,Z1321⟩,⟨Z2222,Z5459,Z2222,Z2222⟩,⟨(R Z3047 u124 124),(R (R Z7192 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z595,Z4418,Z595,Z595⟩,⟨Z1440,Z5089,Z1440,Z1440⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5603,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3433,(R (R Z7458 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R (R Z7471 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z606,Z4445,Z606,Z606⟩,⟨Z1447,(R (R Z5099 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u109 Z2421 109),(R Z5610 u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z160,Z3694,Z160,Z160⟩,⟨Z953,Z4733,Z953,Z953⟩,⟨(R (R Z1627 u16 16) u24 24),Z5203,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2604 113),(R (R Z5744 u60 60) u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨(R Z1116 u24 24),(R Z4885 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1866 u104 104),(R Z5320 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2822,(R (R Z6784 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z499,Z4174,Z499,Z499⟩,⟨Z1329,(R (R Z4988 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2230,(R Z5471 u126 126),Z2230,Z2230⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7227 u24 24) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,(R (R Z7567 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R (R Z719 u77 77) u80 80),Z4534,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5122,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2507 113),(R Z5645 u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z181,Z3739,Z181,Z181⟩,⟨Z986,Z4758,Z986,Z986⟩,⟨Z1712,Z5230,Z1712,Z1712⟩,⟨Z2666,Z5782,Z2666,Z2666⟩⟩,⟨⟨(R u103 Z336 103),Z3992,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1147 u88 88),Z4908,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2023 103),Z5372,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u128 Z2868 128),(R (R Z6819 u24 24) u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z529,Z4214,Z529,Z529⟩,⟨Z1357,(R Z5014 u106 106),Z1357,Z1357⟩,⟨Z2249,(R Z5504 u126 126),Z2249,Z2249⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R (R Z7305 u16 16) u80 80),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R (R Z7643 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4662 u60 60) u106 106) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),(R Z5146 u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2524 49),(R (R Z5691 u106 106) u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,Z4785,Z1023,Z1023⟩,⟨(R u103 Z1808 103),(R (R Z5255 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2731 u101 101) u125 125),(R Z5849 u106 106),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4050,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1195 u88 88),(R (R Z4934 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),Z5411,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2963,Z6863,Z2963,Z2963⟩⟩,⟨⟨Z555,Z4250,Z555,Z555⟩,⟨Z1394,(R Z5049 u126 126),Z1394,Z1394⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5535 u106 106),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3329,(R (R Z7408 u16 16) u80 80),Z3329,Z3329⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3633,(R (R Z7676 u24 24) u88 88),(R u1 Z102 1)⟩,⟨Z908,(R (R Z4700 u60 60) u124 124),Z908,Z908⟩,⟨(R u29 Z1565 29),(R Z5181 u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2556 113),Z5712,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z276,Z3829,Z276,Z276⟩,⟨(R u29 Z1051 29),Z4828,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1833,(R Z5294 u106 106),Z1833,Z1833⟩,⟨(R Z2782 u126 126),(R (R Z5867 u60 60) u124 124),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z465,Z4118,Z465,Z465⟩,⟨(R u93 Z1292 93),Z4966,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,Z5439,Z2198,Z2198⟩,⟨Z3017,(R (R Z7071 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z579,(R (R Z4359 u60 60) u124 124),Z579,Z579⟩,⟨Z1414,Z5068,Z1414,Z1414⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5580,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3385,(R (R Z7438 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,Z7495,(R u65 Z19 65)⟩,⟨(R Z613 u80 80),(R (R Z4460 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1456,(R Z5108 u106 106),Z1456,Z1456⟩,⟨Z2435,Z5616,Z2435,Z2435⟩⟩,⟨⟨Z165,Z3713,Z165,Z165⟩,⟨Z960,Z4739,Z960,Z960⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5209,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2614 113),(R Z5748 u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z314,Z3879,Z314,Z314⟩,⟨(R Z1121 u24 24),(R (R Z4891 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5329,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u103 Z2830 103),(R (R Z6790 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4179 u60 60) u124 124),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1335,Z4996,Z1335,Z1335⟩,⟨Z2235,(R (R (R Z5491 u60 60) u106 106) u124 124),Z2235,Z2235⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7232 u24 24) u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,(R (R Z7575 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z724,(R (R Z4543 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1489 93),Z5126,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z5650 u60 60) u124 124) u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z185,Z3759,Z185,Z185⟩,⟨Z992,(R (R Z4765 u60 60) u124 124),Z992,Z992⟩,⟨Z1736,Z5235,Z1736,Z1736⟩,⟨(R Z2675 u124 124),(R Z5788 u126 126),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z343,(R Z4021 u106 106),Z343,Z343⟩,⟨Z1167,Z4915,Z1167,Z1167⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R Z5379 u60 60) u124 124),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u49 Z2895 49),(R (R Z6826 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z539,Z4229,Z539,Z539⟩,⟨Z1368,(R Z5037 u106 106),Z1368,Z1368⟩,⟨Z2257,(R Z5508 u126 126),Z2257,Z2257⟩,⟨(R u128 (R Z3315 u124 124) 128),(R (R Z7336 u24 24) u88 88),(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,(R (R Z7648 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4667 u106 106) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2528 49),(R Z5696 u126 126),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,⟨Z1030,Z4800,Z1030,Z1030⟩,⟨(R u40 Z1819 40),Z5263,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2745,Z5853,Z2745,Z2745⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4069,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R Z1199 u88 88),Z4947,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2150,(R (R Z5416 u60 60) u124 124),Z2150,Z2150⟩,⟨(R Z2968 u60 60),Z6872,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z559,Z4270,Z559,Z559⟩,⟨Z1401,Z5053,Z1401,Z1401⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z5548 u60 60) u124 124),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3337,(R (R Z7417 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,Z7736,(R u65 Z116 65)⟩,⟨Z923,(R (R Z4711 u60 60) u124 124),Z923,Z923⟩,⟨(R u29 Z1569 29),(R Z5185 u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2576 49),Z5716,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3848,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1070 93),(R Z4836 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1837 40),Z5298,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2796,(R Z5871 u126 126),Z2796,Z2796⟩⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,⟨Z1307,Z4973,Z1307,Z1307⟩,⟨Z2210,Z5443,Z2210,Z2210⟩,⟨Z3037,(R (R Z7115 u24 24) u88 88),Z3037,Z3037⟩⟩,⟨⟨(R Z586 u16 16),Z4379,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1419,Z5075,Z1419,Z1419⟩,⟨(R u45 Z2383 45),(R Z5586 u126 126),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3395,(R (R Z7444 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R (R Z7506 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z671,Z4471,Z671,Z671⟩,⟨(R Z1464 u124 124),(R (R Z5112 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u128 Z2473 128),(R (R (R Z5635 u60 60) u106 106) u124 124),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨Z173,Z3719,Z173,Z173⟩,⟨Z970,(R (R Z4748 u60 60) u124 124),Z970,Z970⟩,⟨(R (R Z1653 u80 80) u88 88),Z5216,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2647,(R Z5752 u126 126),Z2647,Z2647⟩⟩,⟨⟨Z328,Z3883,Z328,Z328⟩,⟨Z1139,(R (R Z4898 u60 60) u124 124),Z1139,Z1139⟩,⟨(R u102 Z1970 102),Z5341,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2835,Z6800,Z2835,Z2835⟩⟩,⟨⟨Z512,Z4188,Z512,Z512⟩,⟨Z1345,Z5002,Z1345,Z1345⟩,⟨Z2239,Z5495,Z2239,Z2239⟩,⟨(R u128 Z3242 128),Z7275,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3538,Z7620,(R u1 Z40 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z4563 u106 106),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1500,(R (R Z5135 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u113 Z2515 113),Z5658,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z189,Z3764,Z189,Z189⟩,⟨Z999,Z4770,Z999,Z999⟩,⟨Z1765,Z5241,Z1765,Z1765⟩,⟨(R Z2679 u124 124),(R (R Z5841 u106 106) u126 126),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z347,(R (R Z4037 u60 60) u124 124),Z347,Z347⟩,⟨(R Z1172 u24 24),Z4920,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u40 Z2049 40),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2927 113),Z6843,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z544,Z4234,Z544,Z544⟩,⟨Z1375,(R Z5041 u106 106),Z1375,Z1375⟩,⟨Z2273,(R (R Z5518 u60 60) u124 124),Z2273,Z2273⟩,⟨Z3319,Z7346,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R (R Z7655 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z883,(R (R Z4682 u60 60) u124 124),Z883,Z883⟩,⟨(R u93 Z1534 93),(R Z5173 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2532 49),(R Z5700 u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z259,Z3817,Z259,Z259⟩,⟨(R Z1037 u88 88),(R (R Z4810 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1824 40),Z5267,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2757 u38 38),(R (R Z5857 u60 60) u124 124),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z4098,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1260 29),Z4955,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2157,Z5426,Z2157,Z2157⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6939 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z563,Z4322,Z563,Z563⟩,⟨Z1406,Z5057,Z1406,Z1406⟩,⟨(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125),(R (R Z5570 u106 106) u126 126),(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125),(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125)⟩,⟨Z3353,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,Z7757,(R u65 Z126 65)⟩,⟨Z930,(R (R (R Z4723 u60 60) u124 124) u126 126),Z930,Z930⟩,⟨(R u93 Z1583 93),(R (R (R Z5190 u60 60) u124 124) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2586 49),(R (R (R Z5735 u60 60) u106 106) u124 124),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z287,Z3855,Z287,Z287⟩,⟨(R u93 Z1083 93),(R Z4847 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z5303,Z1852,Z1852⟩,⟨(R Z2811 u39 39),(R (R Z6752 u24 24) u88 88),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z477,Z4138,Z477,Z477⟩,⟨Z1315,(R Z4977 u126 126),Z1315,Z1315⟩,⟨Z2218,(R Z5452 u126 126),Z2218,Z2218⟩,⟨Z3043,(R (R Z7189 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4410 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1427,(R (R Z5085 u60 60) u124 124),Z1427,Z1427⟩,⟨(R u45 Z2395 45),Z5598,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3427,(R (R Z7454 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,Z7536,(R u65 Z27 65)⟩,⟨(R (R Z695 u13 13) u16 16),(R Z4506 u126 126),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1470 29),Z5116,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2497 49),(R (R Z5640 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z177,Z3729,Z177,Z177⟩,⟨Z981,Z4753,Z981,Z981⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5221,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2654 u60 60),(R Z5773 u106 106),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z332,(R (R Z3963 u60 60) u124 124),Z332,Z332⟩,⟨(R Z1143 u88 88),(R (R Z4902 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R Z5360 u60 60) u124 124),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R u40 Z2846 40),Z6811,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z521,Z4204,Z521,Z521⟩,⟨Z1350,Z5008,Z1350,Z1350⟩,⟨Z2243,(R (R Z5500 u60 60) u124 124),Z2243,Z2243⟩,⟨(R u128 Z3298 128),(R (R Z7300 u16 16) u80 80),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,(R (R Z7638 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R (R Z773 u77 77) u80 80),(R (R Z4580 u60 60) u124 124),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1504 29),(R Z5141 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2519 113),(R Z5687 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z193,Z3771,Z193,Z193⟩,⟨Z1009,Z4780,Z1009,Z1009⟩,⟨(R u103 Z1796 103),(R Z5245 u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2693 49),(R (R Z5845 u106 106) u126 126),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4044 u126 126),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1190,Z4926,Z1190,Z1190⟩,⟨(R u40 (R (R Z2053 u38 38) u39 39) 40),Z5407,(R u40 (R (R Z2053 u38 38) u39 39) 40),(R u40 (R (R Z2053 u38 38) u39 39) 40)⟩,⟨(R Z2942 u125 125),Z6850,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z548,(R (R Z4244 u60 60) u124 124),Z548,Z548⟩,⟨Z1382,(R Z5045 u126 126),Z1382,Z1382⟩,⟨(R (R Z2289 u106 106) u124 124),Z5526,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3325,(R (R Z7401 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R (R Z7670 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z900,Z4692,Z900,Z900⟩,⟨(R u29 Z1555 29),(R Z5177 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),(R (R (R Z5705 u60 60) u124 124) u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3822,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1041 u88 88),Z4820,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u40 Z1829 40),(R Z5275 u126 126),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u102 Z2772 102),(R (R Z5861 u60 60) u124 124),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4112 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1278,Z4962,Z1278,Z1278⟩,⟨Z2189,Z5433,Z2189,Z2189⟩,⟨Z2999,(R (R Z6979 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z568,Z4350,Z568,Z568⟩,⟨Z1410,Z5062,Z1410,Z1410⟩,⟨(R u45 Z2333 45),(R (R Z5574 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3375,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z934,(R (R Z4728 u60 60) u124 124),Z934,Z934⟩,⟨(R u93 Z1593 93),Z5194,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),Z5739,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3866,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1101,(R Z4857 u126 126),Z1101,Z1101⟩,⟨Z1859,(R (R Z5307 u60 60) u124 124),Z1859,Z1859⟩,⟨Z2817,(R (R Z6780 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z488,(R Z4161 u106 106),Z488,Z488⟩,⟨Z1322,(R Z4984 u106 106),Z1322,Z1322⟩,⟨Z2223,(R (R Z5461 u60 60) u124 124),Z2223,Z2223⟩,⟨(R Z3048 u124 124),(R (R Z7193 u16 16) u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z599,Z4422,Z599,Z599⟩,⟨Z1441,Z5092,Z1441,Z1441⟩,⟨(R u109 Z2411 109),Z5604,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3434,(R (R Z7459 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39509 ok39509)
