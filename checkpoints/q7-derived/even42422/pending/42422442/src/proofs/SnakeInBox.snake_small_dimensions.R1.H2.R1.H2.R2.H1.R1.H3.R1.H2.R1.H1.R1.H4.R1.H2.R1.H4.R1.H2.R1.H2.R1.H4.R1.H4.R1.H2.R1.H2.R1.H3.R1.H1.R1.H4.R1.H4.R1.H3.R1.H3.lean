import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s37085 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 1062939679260966920) (lf 57349)) (node (lf 1417385) (lf 1008906378532118582) (lf 140753998643318) (lf 1417385)) (node (lf 6376005647) (lf 8855446054063609479208) (lf 6376005647) (lf 6376005647)) (node (lf 1941613) (lf 1117010363788755030) (lf 1941613) (lf 1941613))) (node (node (lf 25840603750407) (lf 3457359) (lf 130849266335756) (lf 25840603750407)) (node (lf 7010591510958326464662) (lf 1080976068271767587) (lf 1153056760509939822) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1080958477025542188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1657386792662138960) (lf 138004279394318) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10551960982613777367054) (lf 3416479) (lf 1107986673335975956) (lf 10551960982613777367054)) (node (lf 8523358271) (lf 9297915704756752678942) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 8265006135112823734324) (lf 8523604055) (lf 8523604055)) (node (lf 113038991888536552793096246) (lf 1044926383417786406) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12416524455) (lf 92369916510248) (lf 1153040262869221412) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 9298122870339612098590) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 9298059838636526469184) (lf 16443547813) (lf 16443547813)) (node (lf 9445872513899808129212) (lf 127551604064336) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597587) (lf 3522861) (lf 130854232637448) (lf 1597587)) (node (lf 12282405043) (lf 918841539252813888) (lf 1153040265016705092) (lf 12282405043)) (node (lf 62127843418185) (lf 9150368781461153497132) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091627) (lf 90170355646472) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 172037) (lf 3490139) (lf 1044925280483049486) (lf 172037)) (node (lf 1116994424628740264) (lf 1080981569252753494) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 123709622509769) (lf 7896026214343152943150) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852679219) (lf 1130531059751780372) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351717) (lf 774706001822973982) (lf 1062950677196406806) (lf 1351717)) (node (lf 175926223028284) (lf 7084333437505344225310) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821471) (lf 8855401024664405458996) (lf 17248821471) (lf 17248821471)) (node (lf 66528440393817) (lf 118759605100632) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11745452171) (lf 1116999921515298860) (lf 140749837746214) (lf 11745452171)) (node (lf 57730333745221) (lf 7895981175048344272936) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 1008911878103760960) (lf 15638257831) (lf 15638257831)) (node (lf 141303956119745) (lf 140754334449752) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 107763146588293) (lf 3391803) (lf 127550328799240) (lf 107763146588293)) (node (lf 99517816152213) (lf 105561572507683) (lf 9076861042636729712710) (lf 99517816152213)) (node (lf 14832672917) (lf 7379562415175108132908) (lf 14832672917) (lf 14832672917)) (node (lf 9298240007368015970476) (lf 129752774836232) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118208171532435) (lf 3211625) (lf 972886377069330446) (lf 118208171532435)) (node (lf 1564851) (lf 1135030264486920288) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 8855337970971087274030) (lf 1810635) (lf 1810635)) (node (lf 16712114419) (lf 140754333909014) (lf 16712114419) (lf 16712114419))) (node (node (lf 1368103) (lf 1008895937332641822) (lf 9003074039953478221846) (lf 1368103)) (node (lf 565315) (lf 9297969747952281223198) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 9150449851752004452406) (lf 1990885) (lf 1990885)) (node (lf 141303956283609) (lf 107762542051396) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12684992677) (lf 1008901980485607470) (lf 1153051258119880742) (lf 12684992677)) (node (lf 118760746303684) (lf 7527082322370501181480) (lf 118760746303684) (lf 118760746303684)) (node (lf 66527500509225) (lf 8855446071655795523656) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326211) (lf 1108016360619688046) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2751537159) (lf 3260741) (lf 91262015356940) (lf 2751537159)) (node (lf 65424633258023) (lf 1117002666804314147) (lf 8781713147352444665944) (lf 65424633258023)) (node (lf 103366625961301253300994070) (lf 8265060173910305767468) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7449927727) (lf 138004279394316) (lf 7449927727) (lf 7449927727))) (node (node (lf 153933104447496) (lf 3228021) (lf 1108015258624950286) (lf 153933104447496)) (node (lf 4094074925) (lf 136350381621368) (lf 4094074925) (lf 4094074925)) (node (lf 794717) (lf 9150593962542034059310) (lf 794717) (lf 794717)) (node (lf 2023543) (lf 1130534359360454692) (lf 2023543) (lf 2023543))) (node (node (lf 127005338427527) (lf 900812289282998307) (lf 882795692287361060) (lf 127005338427527)) (node (lf 112713432342661) (lf 864777998329970718) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 9150548930943806783542) (lf 7047258181) (lf 7047258181)) (node (lf 1024123) (lf 108859906195526) (lf 1024123) (lf 1024123))) (node (node (lf 16040452267) (lf 1008913530995081268) (lf 1062968271664152664) (lf 16040452267)) (node (lf 59928551661581) (lf 7896107275837910876200) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835670185) (lf 9298167931624653324364) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244303) (lf 5368823816) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 91264834125832) (lf 77978150488493595035746308)) (node (lf 1974445) (lf 1135007172595253302) (lf 8781541999571487998020) (lf 1974445)) (node (lf 7449665551) (lf 9150666016837537234984) (lf 7449665551) (lf 7449665551)) (node (lf 68726792478797) (lf 1080987064327864416) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961448981879698046982) (lf 3162451) (lf 1108015258624950284) (lf 9961448981879698046982)) (node (lf 9076653869361651826838) (lf 1117004868713644108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288983) (lf 7084360467899201519662) (lf 6510288983) (lf 6510288983)) (node (lf 16175194349) (lf 138005084798990) (lf 16175194349) (lf 16175194349))) (node (node (lf 15101075615) (lf 3539325) (lf 1071938082557263892) (lf 15101075615)) (node (lf 4228243487) (lf 6715389548831227346974) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 864790092957876276) (lf 8523603999) (lf 8523603999)) (node (lf 136905775440055) (lf 1071947981182058534) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15637749925) (lf 864785697394393132) (lf 8781713118765142343716) (lf 15637749925)) (node (lf 48933166964805) (lf 9298167906335885885470) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 8855355995265201438784) (lf 7986815079) (lf 7986815079)) (node (lf 14093884496544902529086) (lf 130852286480464) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 891820483057057800) (lf 1409359877)) (node (lf 16308920467) (lf 1008911876090232867) (lf 972886377069412422) (lf 16308920467)) (node (lf 1728595) (lf 7379508371979579588652) (lf 1728595) (lf 1728595)) (node (lf 130307900154029) (lf 12349300744) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 98966046916740) (lf 3408225) (lf 891803990382395406) (lf 98966046916740)) (node (lf 499755) (lf 1117010368419266646) (lf 499755) (lf 499755)) (node (lf 16711950553) (lf 819750798149206062) (lf 16711950553) (lf 16711950553)) (node (lf 16577880275) (lf 140754333892628) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274378863047984037892) (lf 819744752982736926) (lf 7969885235038023893014) (lf 88255274378863047984037892)) (node (lf 21475369020) (lf 8264925058224903012382) (lf 21475369020) (lf 21475369020)) (node (lf 1153045214564942040) (lf 9298167918430513791028) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1693419988264583256) (lf 129754721378412) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1417261) (lf 94568939765804) (lf 1044926379995037734) (lf 1417261)) (node (lf 48933703852041) (lf 9297933724652820332584) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 9298276011418640646208) (lf 16577781959) (lf 16577781959)) (node (lf 1157563659344150720) (lf 1130534363923857512) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 1044953867785797640) (lf 2617319431)) (node (lf 101716973625493) (lf 918844280247222307) (lf 1071975465952673872) (lf 101716973625493)) (node (lf 1098999269854691476) (lf 8855301941074556616748) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 69826572574827) (lf 134150821412872) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118209782210711) (lf 3457387) (lf 140750776483854) (lf 118209782210711)) (node (lf 1466539) (lf 123158389571680) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 7896125293534955274286) (lf 1827019) (lf 1827019)) (node (lf 16443662517) (lf 138001058660388) (lf 16443662517) (lf 16443662517))) (node (node (lf 30239724199943) (lf 1080950779504255006) (lf 747687703466000420) (lf 30239724199943)) (node (lf 1614019) (lf 7527091324072197799966) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 8265042165009354391606) (lf 1990887) (lf 1990887)) (node (lf 136905641107641) (lf 1130522266879852612) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1062952877763674276) (lf 1135002771931029550) (lf 140750643200068) (lf 1062952877763674276)) (node (lf 127557845983428) (lf 7084369471799921393704) (lf 127557845983428) (lf 127557845983428)) (node (lf 108807751456828358694338600) (lf 9150666034429723279432) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3482023) (lf 140754334629998) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006739467) (lf 3211591) (lf 972859988789870604) (lf 1006739467)) (node (lf 11437512784544503578662) (lf 1135017065582231619) (lf 9076870059731589120088) (lf 11437512784544503578662)) (node (lf 119311441748119) (lf 918828890439909420) (lf 119311441748119) (lf 119311441748119)) (node (lf 1080995317913796782) (lf 138005084798988) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1302683) (lf 3252619) (lf 7969669061156398088212) (lf 1302683)) (node (lf 8389107757) (lf 138551552360572) (lf 8389107757) (lf 8389107757)) (node (lf 1843421) (lf 9298239972726016966702) (lf 1843421) (lf 1843421)) (node (lf 69827109511271) (lf 1130538757407031332) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 8486322021408760414342) (lf 918826688060915747) (lf 8781541981979301953572) (lf 8486322021408760414342)) (node (lf 13758931077) (lf 9150485867354883948574) (lf 13758931077) (lf 13758931077)) (node (lf 7315693605) (lf 9150593966940080570422) (lf 7315693605) (lf 7315693605)) (node (lf 2056435) (lf 1044943975603830854) (lf 2056435) (lf 2056435))) (node (node (lf 131403384971431) (lf 1135006070465912884) (lf 140751985377368) (lf 131403384971431)) (node (lf 130305886871749) (lf 9298059825442386935848) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150634525732254580904) (lf 1080976069211586636) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375389) (lf 130849265795080) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1071947978161569800) (lf 1597573)) (node (lf 1080969475363537064) (lf 100064014393398) (lf 1044942872669454404) (lf 1080969475363537064)) (node (lf 12322920488879004368910) (lf 1116985075021316136) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 68727060930605) (lf 1117024657439916144) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570207763) (lf 3359063) (lf 891795194289242126) (lf 5570207763)) (node (lf 136901614297269) (lf 1135019264605519939) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769417) (lf 8264952088618760306734) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303419347177) (lf 698140415546802196) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 303139) (lf 3441023) (lf 828752501456273430) (lf 303139)) (node (lf 12953575599) (lf 7895981169550786134046) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 9150485879449511854132) (lf 1843297) (lf 1843297)) (node (lf 1117028513516142806) (lf 140748629696550) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1400875) (lf 918841537910636588) (lf 891813892429758502) (lf 1400875)) (node (lf 57729796874311) (lf 1080950780444147742) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 8265105220901695832128) (lf 7449927751) (lf 7449927751)) (node (lf 141304224751857) (lf 17181139024) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 1071964470836232200) (lf 2483134469)) (node (lf 64324987412501) (lf 1080969474624847936) (lf 8560262136579375169606) (lf 64324987412501)) (node (lf 1728659) (lf 810742499382820908) (lf 1728659) (lf 1728659)) (node (lf 132507057627309) (lf 108862053597192) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2080563207) (lf 3514795) (lf 140748628738062) (lf 2080563207)) (node (lf 1007679) (lf 117658683949142) (lf 1007679) (lf 1007679)) (node (lf 778333) (lf 8265006131814288850990) (lf 778333) (lf 778333)) (node (lf 66528306159669) (lf 882790749182656534) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 125906229469349) (lf 878307491057238046) (lf 1044917583902015510) (lf 125906229469349)) (node (lf 12953559225) (lf 783713205037154334) (lf 12953559225) (lf 12953559225)) (node (lf 827427) (lf 1080962875072053300) (lf 827427) (lf 827427)) (node (lf 136905775554793) (lf 134152767889524) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11068316684945203691532) (lf 864786796906020910) (lf 8560262118987189125158) (lf 11068316684945203691532)) (node (lf 99135164195684672269221896) (lf 7527055300772736909352) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642343) (lf 8855355999663247949896) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162371) (lf 1130534364192292972) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 1062977062656868360) (lf 4764852231)) (node (lf 134702322458773) (lf 963880277192015939) (lf 1062977062656868432) (lf 134702322458773)) (node (lf 1761367) (lf 7527172396562072010796) (lf 1761367) (lf 1761367)) (node (lf 7584211047) (lf 17181138952) (lf 7584211047) (lf 7584211047))) (node (node (lf 963870386419851410) (lf 3285391) (lf 130849266335758) (lf 963870386419851410)) (node (lf 2056363) (lf 1135039058432458864) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 9298077843139431333934) (lf 2056403) (lf 2056403)) (node (lf 16712114405) (lf 90170356006948) (lf 16712114405) (lf 16712114405))) (node (node (lf 88859811120682653817520134) (lf 1135014319085289502) (lf 891813892295540772) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 819742002056183838) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 900819989488533558) (lf 1925315) (lf 1925315)) (node (lf 136904835801273) (lf 1071964473856475204) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34637770711055) (lf 107214061682734) (lf 1071965575314260038) (lf 34637770711055)) (node (lf 13758980235) (lf 7379562412976084877352) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 1117002667207360584) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178761) (lf 108856348868616) (lf 3178761) (lf 3178761)))) (node (node (node (lf 5167489035) (lf 3408201) (lf 127555697704972) (lf 5167489035)) (node (lf 93696104730988573316399126) (lf 109964250038344) (lf 1153051262549065832) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 9298122878036193493036) (lf 119311441649815) (lf 119311441649815)) (node (lf 1974385) (lf 12349300750) (lf 1974385) (lf 1974385))) (node (node (lf 156136825323532) (lf 3375481) (lf 8781388850795878055956) (lf 156136825323532)) (node (lf 12685058221) (lf 6715371534432717832222) (lf 12685058221) (lf 12685058221)) (node (lf 2072797) (lf 1135002772065714222) (lf 2072797) (lf 2072797)) (node (lf 66528440148023) (lf 138001058676774) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 57727112241189) (lf 1008898686447255592) (lf 1062939679261327396) (lf 57727112241189)) (node (lf 5839052807) (lf 8265060166213724373022) (lf 5839052807) (lf 5839052807)) (node (lf 15906709733) (lf 9298239977124063477814) (lf 15906709733) (lf 15906709733)) (node (lf 14020088513050675347516) (lf 1071965573368102982) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1433773) (lf 864791194952532022) (lf 1071986466035187820) (lf 1433773)) (node (lf 129756131049668) (lf 8855355982071061905448) (lf 129756131049668) (lf 129756131049668)) (node (lf 7449976939) (lf 8855446079352376918102) (lf 7449976939) (lf 7449976939)) (node (lf 3490077) (lf 101165136265224) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 12348686344) (lf 1597575)) (node (lf 7717953587) (lf 900827140743299136) (lf 140750642348100) (lf 7717953587)) (node (lf 6510223433) (lf 7527055302971760164908) (lf 6510223433) (lf 6510223433)) (node (lf 68726792233005) (lf 10401988616) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 3277145) (lf 101166075904014) (lf 14161207443)) (node (lf 136901614280873) (lf 112163273293900) (lf 136901614280873) (lf 136901614280873)) (node (lf 12691900407449987498056) (lf 810743598894448686) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153054011731837160) (lf 138001058529300) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1351843) (lf 95668450910254) (lf 8707610882799672016918) (lf 1351843)) (node (lf 12819226783) (lf 9297933719155262193694) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 8855355988668131672116) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1117028512710705334) (lf 108864000450630) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7181033515) (lf 1008900885470511148) (lf 1062950678270148646) (lf 7181033515)) (node (lf 57729259986953) (lf 6420241649148895789096) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 963875881829974080) (lf 6912794663) (lf 6912794663)) (node (lf 141304224686273) (lf 1130531064315183192) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 1044943972181000200) (lf 4630814725)) (node (lf 11363716799950764785684) (lf 1116998268757762112) (lf 8707908146763358076998) (lf 11363716799950764785684)) (node (lf 14161584277) (lf 8264961094718503436332) (lf 14161584277) (lf 14161584277)) (node (lf 139104127393965) (lf 118757658394632) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838921751) (lf 3260771) (lf 891820483057057806) (lf 5838921751)) (node (lf 1548467) (lf 1080987068958376032) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 864786794422992942) (lf 778315) (lf 778315)) (node (lf 13724936103172250681444) (lf 1130533258909286422) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 8412526040113757855906) (lf 918821190502998046) (lf 8707836062781040951318) (lf 8412526040113757855906)) (node (lf 17248559289) (lf 7896017198347805163550) (lf 17248559289) (lf 17248559289)) (node (lf 942147) (lf 7527136373262611120182) (lf 942147) (lf 942147)) (node (lf 136905775456473) (lf 17181376667) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11068532865973856010252) (lf 918829986595848227) (lf 8781695105466144456742) (lf 11068532865973856010252)) (node (lf 128106595147973) (lf 9297942731852075089960) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731139051561) (lf 8855401035659521736776) (lf 57731139051561) (lf 57731139051561)) (node (lf 3227907) (lf 140753327317100) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 1071986461069115400) (lf 11208417415)) (node (lf 9002839869819446395028) (lf 1008916280780783688) (lf 1108015258624950352) (lf 9002839869819446395028)) (node (lf 65426781003847) (lf 9150485875051465343020) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523735147) (lf 12349300748) (lf 8523735147) (lf 8523735147))) (node (node (lf 1543675913) (lf 3482023) (lf 1071975465952673806) (lf 1543675913)) (node (lf 4362575925) (lf 131949851967555) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 9150548926545760272430) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664461493) (lf 1130531060825522212) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100616656707719) (lf 774711505823563816) (lf 1062950678135930916) (lf 100616656707719)) (node (lf 11953940559313576148996) (lf 8265006123018195828766) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8929278100447367282850) (lf 9298077847537477845046) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9187586568371679461560) (lf 140750642962500) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11142328842320922066958) (lf 918841538447507508) (lf 129754720993360) (lf 11142328842320922066958)) (node (lf 59928551710733) (lf 8855301938875533361192) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835899593) (lf 9298122895628379537484) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178765) (lf 91262015356936) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9887797121270128132100) (lf 3457357) (lf 108857020432396) (lf 9887797121270128132100)) (node (lf 101717107859607) (lf 963882483530252364) (lf 1153052362329145452) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 9298167914032467279916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 62129722695761) (lf 138001997414414) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302559) (lf 3187075) (lf 972878684514615316) (lf 1302559)) (node (lf 1564735) (lf 7895963155152276619294) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 819754096684089396) (lf 794719) (lf 794719)) (node (lf 69826975162455) (lf 91269867634726) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10920940888539839889416) (lf 1116985077504344104) (lf 140748494864420) (lf 10920940888539839889416)) (node (lf 127007083520135) (lf 918821193858514974) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443613413) (lf 7896107289032050409536) (lf 16443613413) (lf 16443613413)) (node (lf 141304224719085) (lf 140750777180230) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1581231) (lf 918834384642531382) (lf 1099009163311087726) (lf 1581231)) (node (lf 7449747531) (lf 8265105207707556298792) (lf 7449747531) (lf 7449747531)) (node (lf 15906726059) (lf 9150666042126304673878) (lf 15906726059) (lf 15906726059)) (node (lf 3440927) (lf 891802890870751240) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 1071946878649925640) (lf 286725)) (node (lf 16174653609) (lf 1008913531129298998) (lf 891820483728162884) (lf 16174653609)) (node (lf 7449747471) (lf 9150593959243499175976) (lf 7449747471) (lf 7449747471)) (node (lf 68727060930667) (lf 1135024762298269782) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2080497671) (lf 3539279) (lf 17180524556) (lf 2080497671)) (node (lf 9076653869361651925158) (lf 1080976071694614604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 9298276000423524368428) (lf 1777753) (lf 1777753)) (node (lf 1657386792527921232) (lf 129752774836238) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 999903581552459926) (lf 3441021) (lf 972858889278717972) (lf 999903581552459926)) (node (lf 4228309039) (lf 756691607272882206) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 8855301945472603127860) (lf 6376054815) (lf 6376054815)) (node (lf 136905775538391) (lf 1130531060959739942) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15637749927) (lf 783720904101576748) (lf 8707908128071660404772) (lf 15637749927)) (node (lf 1035945575395639430) (lf 963857190132301854) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 900825487046672448) (lf 15369543845) (lf 15369543845)) (node (lf 9335178535360133824700) (lf 138004279394384) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 134152767569928) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 963875884313002048) (lf 1153049061109858372) (lf 12148170899)) (node (lf 62128917192781) (lf 9297942734051098345516) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873101) (lf 137999715434504) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 434197) (lf 3539291) (lf 1062939679260966926) (lf 434197)) (node (lf 1116998273120780456) (lf 1080981565829988419) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 136904298930391) (lf 8264961095818015064110) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986896979) (lf 1130533258775068692) (lf 7986896979) (lf 7986896979))) (node (node (lf 29140078370853) (lf 783715955963707422) (lf 140749837615126) (lf 29140078370853)) (node (lf 175926223028284) (lf 7379481342685233922078) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305049) (lf 963869284760207412) (lf 15101305049) (lf 15101305049)) (node (lf 66528440295513) (lf 138003206307928) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15772016811) (lf 1135001675037114412) (lf 882796791798988838) (lf 15772016811)) (node (lf 48933166948361) (lf 8264916056523206393896) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 9150666030031676768320) (lf 16577847527) (lf 16577847527)) (node (lf 141303419248833) (lf 1062977065811017832) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1105927) (lf 3440955) (lf 129749620490248) (lf 1105927)) (node (lf 103916265447589) (lf 105564056043584) (lf 1153052359779008582) (lf 103916265447589)) (node (lf 16443285653) (lf 7527136367765052981292) (lf 16443285653) (lf 16443285653)) (node (lf 9298226494919463764140) (lf 138004547862536) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782145171) (lf 3260777) (lf 1044943972181000206) (lf 118209782145171)) (node (lf 1564843) (lf 123153758814243) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 9150485876150976970798) (lf 2056413) (lf 2056413)) (node (lf 136905641320629) (lf 747687708499165220) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 30239724216359) (lf 1008893184392585246) (lf 9076861016248450646038) (lf 30239724216359)) (node (lf 581699) (lf 810734802801426462) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 9298023804341949300790) (lf 1876163) (lf 1876163)) (node (lf 141303956283577) (lf 107760394567748) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15906218149) (lf 1008913530592428078) (lf 1153052357631524902) (lf 15906218149)) (node (lf 127556839325892) (lf 8264952085320225423400) (lf 127556839325892) (lf 127556839325892)) (node (lf 108807751488355205487820872) (lf 9150593976835685220424) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3350935) (lf 1130538762373087342) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751537157) (lf 3293509) (lf 108856348885004) (lf 2751537157)) (node (lf 65425170161703) (lf 1117002666804314179) (lf 9076861052532334362712) (lf 65425170161703)) (node (lf 103367511432038939215151126) (lf 8855355984270085161004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523735087) (lf 129752774836236) (lf 8523735087) (lf 8523735087))) (node (node (lf 153937533648916) (lf 3277173) (lf 1108016358136594446) (lf 153937533648916)) (node (lf 499765) (lf 136347898544195) (lf 499765) (lf 499765)) (node (lf 8389369933) (lf 9298167915131978907694) (lf 8389369933) (lf 8389369933)) (node (lf 69827109511283) (lf 1098968479434702884) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 6715398561535624495238) (lf 900812295390167080) (lf 891802891542118436) (lf 6715398561535624495238)) (node (lf 15369576645) (lf 7896107270340352737310) (lf 15369576645) (lf 15369576645)) (node (lf 7047258149) (lf 9298122883533751631926) (lf 7047258149) (lf 7047258149)) (node (lf 1040507) (lf 138001997496390) (lf 1040507) (lf 1040507))) (node (node (lf 12819226791) (lf 1080962877555081268) (lf 1071975470918910040) (lf 12819226791)) (node (lf 100344827939109294114947140) (lf 8265042157312772997160) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579048063176) (lf 1008918475173527628) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375385) (lf 118753161494536) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 972868784883023880) (lf 1106053)) (node (lf 1581225) (lf 1135007169977540662) (lf 9076689904751377694788) (lf 1581225)) (node (lf 12322920488879407054918) (lf 9298239969427482083368) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 68726792478765) (lf 1117015861346893920) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1204243) (lf 3277139) (lf 140753326931980) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1117004865827602499) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 7379508373079091216430) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303419363561) (lf 138005219033102) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1843393) (lf 3359103) (lf 1153049057888632852) (lf 1843393)) (node (lf 8523341871) (lf 7084324430306089467934) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 7896107282434980642868) (lf 15101321431) (lf 15101321431)) (node (lf 136905775308983) (lf 1130534359494672422) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 128105521160357) (lf 864785690951942188) (lf 9076861023945032040484) (lf 128105521160357)) (node (lf 57729259987013) (lf 1008893186406088734) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 9150503900445091135552) (lf 7047274567) (lf 7047274567)) (node (lf 14093884496544902398014) (lf 138004682096720) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483101701) (lf 3522863) (lf 107757508788232) (lf 2483101701)) (node (lf 1482805) (lf 1008911880586788928) (lf 1044943972181082182) (lf 1482805)) (node (lf 12470512451469747699730) (lf 8264952087519248678956) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104396091621) (lf 16845832200) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 3440993) (lf 91264834125838) (lf 1237015)) (node (lf 1007677) (lf 1135024764781297750) (lf 1007677) (lf 1007677)) (node (lf 16711885001) (lf 7379562416274619760686) (lf 16711885001) (lf 16711885001)) (node (lf 9224480056519836713138) (lf 738675561106538518) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274414891845003001860) (lf 819741998096760862) (lf 8781541974282720559126) (lf 88255274414891845003001860)) (node (lf 12953575609) (lf 8855220868584682405918) (lf 12953575609) (lf 12953575609)) (node (lf 843877) (lf 1008905281033994292) (lf 843877) (lf 843877)) (node (lf 1693419988264484952) (lf 138004548485228) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 24741897609229) (lf 94566456254508) (lf 1062940778772955174) (lf 24741897609229)) (node (lf 57729796874249) (lf 774711503340535848) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1116998269160849472) (lf 16577781927) (lf 16577781927)) (node (lf 1157563658807279808) (lf 1130538761970434152) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 1062968266563715080) (lf 4764803079)) (node (lf 134702591025317) (lf 918844280247222339) (lf 1098997064119550032) (lf 134702591025317)) (node (lf 1098997070428668052) (lf 9150449846254446313516) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7584211051) (lf 138005084798984) (lf 7584211051) (lf 7584211051))) (node (node (lf 118209782145159) (lf 3195245) (lf 118753162035214) (lf 118209782145159)) (node (lf 1466523) (lf 1117024659922944112) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 8265060175009817395246) (lf 2056415) (lf 2056415)) (node (lf 139104933028069) (lf 882795697320525860) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 56628540203047) (lf 1116979577060089886) (lf 7969741127546529169444) (lf 56628540203047)) (node (lf 1630403) (lf 8264961087021922041886) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 8855337975369133785142) (lf 1892547) (lf 1892547)) (node (lf 141303956185305) (lf 1130531062973005892) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1433647) (lf 1135014320159031342) (lf 108863999836230) (lf 1433647)) (node (lf 1663051) (lf 7379517376979811090472) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 9298239987019668127816) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3514795) (lf 140754334679156) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033271307) (lf 3260743) (lf 1107967979624251404) (lf 5033271307)) (node (lf 11437512784544503578646) (lf 1135017070347386952) (lf 1153052360986968152) (lf 11437512784544503578646)) (node (lf 135804653084887) (lf 8265105209906579554348) (lf 135804653084887) (lf 135804653084887)) (node (lf 131957436268718) (lf 17181925388) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1269907) (lf 3277175) (lf 8707538824106122330132) (lf 1269907)) (node (lf 1024061) (lf 6346436652957855711262) (lf 1024061) (lf 1024061)) (node (lf 15101305037) (lf 1080959576537169966) (lf 15101305037) (lf 15101305037)) (node (lf 69827109511255) (lf 140748495478820) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8486322024707295297670) (lf 918826693899681832) (lf 1153030367264423972) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 9298059819944828796958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 9298167919530025418806) (lf 7852564549) (lf 7852564549)) (node (lf 2056427) (lf 1130531063107223622) (lf 2056427) (lf 2056427))) (node (node (lf 1071961176664260774) (lf 1135014320561684532) (lf 1062977067757174888) (lf 1071961176664260774)) (node (lf 130306960629957) (lf 900812292907139112) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579047833768) (lf 9298276018015710412876) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3391773) (lf 17179983880) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 140748628738056) (lf 1138823)) (node (lf 1466419) (lf 900825483422728227) (lf 1062957271447371844) (lf 1466419)) (node (lf 5436448841) (lf 6641611587432091074604) (lf 5436448841) (lf 5436448841)) (node (lf 62129722466349) (lf 1135039055949430896) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5570224147) (lf 3408215) (lf 82468740972558) (lf 5570224147)) (node (lf 136902151184567) (lf 1135019269370642508) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288969) (lf 8855247898978539700270) (lf 6510288969) (lf 6510288969)) (node (lf 16175177961) (lf 738675560972320788) (lf 16175177961) (lf 16175177961))) (node (node (lf 319523) (lf 3473791) (lf 7305649325995941199894) (lf 319523)) (node (lf 12953575583) (lf 8264916051025648255006) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 900818889976905780) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1117028513516142774) (lf 140754334040102) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 3154485291) (lf 963864884028997667) (lf 101166210482214) (lf 3154485291)) (node (lf 44535120453641) (lf 9298275992726942973982) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 8855401031261475225664) (lf 7449927719) (lf 7449927719)) (node (lf 141304224751841) (lf 17180876880) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 140750642249736) (lf 4630618117)) (node (lf 64324987297813) (lf 1080969471201927232) (lf 8707836089169320017990) (lf 64324987297813)) (node (lf 16309215443) (lf 7084369473998944649260) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590605) (lf 138001997414408) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3691241495) (lf 3539297) (lf 118759604551694) (lf 3691241495)) (node (lf 417835) (lf 117656200593475) (lf 417835) (lf 417835)) (node (lf 761939) (lf 8855301942174068244526) (lf 761939) (lf 761939)) (node (lf 68727329415221) (lf 972862741730230294) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 125906229502117) (lf 900806791724818462) (lf 1071939182068891670) (lf 125906229502117)) (node (lf 1581245) (lf 7084360459103108497438) (lf 1581245) (lf 1581245)) (node (lf 843843) (lf 1116991672091082804) (lf 843843) (lf 843843)) (node (lf 136905775554745) (lf 138005085356148) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11068532865973856059428) (lf 864786790463569966) (lf 8781623047872106397734) (lf 11068532865973856059428)) (node (lf 99135754491495030974873608) (lf 8264925063722461151272) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 66527500754985) (lf 9298077857433082495048) (lf 66527500754985) (lf 66527500754985)) (node (lf 3187075) (lf 1130537662727225452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 1071984262045827080) (lf 2617434119)) (node (lf 6936804533563976614036) (lf 963880284506996808) (lf 1071984262045827152) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 7896107278036934131756) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523751535) (lf 17181925384) (lf 8523751535) (lf 8523751535))) (node (node (lf 963870385950048390) (lf 3375473) (lf 135247849717774) (lf 963870385950048390)) (node (lf 2056347) (lf 1135039055815114819) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 918829989951537198) (lf 1728667) (lf 1728667)) (node (lf 136905641205941) (lf 137999715794980) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88859811120685952352403462) (lf 86869874597918) (lf 101166076264484) (lf 88859811120685952352403462)) (node (lf 11953940561512800755778) (lf 7379562407478526738462) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925283) (lf 7896125297933001785398) (lf 1925283) (lf 1925283)) (node (lf 9445854497302812360920) (lf 1130534361507938372) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 61026049777679) (lf 864790095440904244) (lf 140750777417798) (lf 61026049777679)) (node (lf 15772246155) (lf 7527136365566029725736) (lf 15772246155) (lf 15772246155)) (node (lf 136904835915977) (lf 1135017065716875336) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211529) (lf 5368807432) (lf 3211529) (lf 3211529)))) (node (node (node (lf 3020005381) (lf 3457353) (lf 17181376524) (lf 3020005381)) (node (lf 101717107957927) (lf 963882476215304227) (lf 9076870068527682142312) (lf 101717107957927)) (node (lf 135804250415255) (lf 963864886713696300) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856946281) (lf 16845832206) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 156136825651220) (lf 3424633) (lf 828753600833699860) (lf 156136825651220)) (node (lf 16980091061) (lf 7084306415907579953182) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 7084369478396991160372) (lf 16980353229) (lf 16980353229)) (node (lf 69826975260759) (lf 1130511269750145062) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 57727112241161) (lf 1008913530189774888) (lf 1071946878650286116) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 8855355976573503766558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 1116992771602710582) (lf 16443580645) (lf 16443580645)) (node (lf 14020088513050675216444) (lf 1130534361642156102) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 16174669997) (lf 864791188510081078) (lf 1099008063799459948) (lf 16174669997)) (node (lf 129757137707210) (lf 9150503887250951602216) (lf 129757137707210) (lf 129757137707210)) (node (lf 109412288176133265261412394) (lf 9150593984532266614870) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3522845) (lf 972859988789870600) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335435) (lf 3375405) (lf 118759604551688) (lf 1335435)) (node (lf 3691405331) (lf 918839882200645667) (lf 8560262135479863541828) (lf 3691405331)) (node (lf 7583965257) (lf 7895990184446622285868) (lf 7583965257) (lf 7583965257)) (node (lf 110016824881924623630630988) (lf 16844439560) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7748434236364146507923) (lf 3359067) (lf 891802890870751246) (lf 7748434236364146507923)) (node (lf 136902151184553) (lf 1008923975214694486) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101272279) (lf 7084369475098456277038) (lf 15101272279) (lf 15101272279)) (node (lf 1990771) (lf 137998642053140) (lf 1990771) (lf 1990771))) (node (node (lf 1368227) (lf 112163272884259) (lf 891813891356016662) (lf 1368227)) (node (lf 864796144030826654) (lf 774706005782396958) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457315920) (lf 9150503893848021368884) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1112522164304265398) (lf 138001998348358) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11745468587) (lf 1008913530458210348) (lf 1071957877524906022) (lf 11745468587)) (node (lf 48933703852101) (lf 7084324435803647606824) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 8855446067257749012544) (lf 16040927463) (lf 16040927463)) (node (lf 141304224555201) (lf 1062968269717995608) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 1071965570347876360) (lf 11074183301)) (node (lf 11363716799950764670996) (lf 1135012670153392192) (lf 8781695123058330501190) (lf 11363716799950764670996)) (node (lf 16443449541) (lf 8855256905078282829868) (lf 16443449541) (lf 16443449541)) (node (lf 9298240007368016167116) (lf 138003205521416) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 30238650327059) (lf 3309923) (lf 107757508788238) (lf 30238650327059)) (node (lf 1548459) (lf 1117015860944044099) (lf 1548459) (lf 1548459)) (node (lf 12765696389844770111562) (lf 7527172397661583638574) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 13724936103172250681396) (lf 1071941933532561430) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 8412490009117514285188) (lf 918841536971112478) (lf 8781623039076013375510) (lf 8412490009117514285188)) (node (lf 17248559289) (lf 8264952079822667284510) (lf 17248559289) (lf 17248559289)) (node (lf 106994141370981130044981282) (lf 7896071254737473241142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775456441) (lf 17181925560) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11611234469) (lf 918841538044854318) (lf 1153049059096592422) (lf 11611234469)) (node (lf 128107668906183) (lf 783718702595293224) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642313) (lf 9150548940839411433544) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260675) (lf 140754334613612) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 1108015258624950280) (lf 13355901063)) (node (lf 9002857884217955877012) (lf 1080973872671359048) (lf 140753326932048) (lf 9002857884217955877012)) (node (lf 65426781003799) (lf 9298059827641410191404) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826438324271) (lf 16845832204) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5972877333) (lf 3539313) (lf 140751984590862) (lf 5972877333)) (node (lf 4362575917) (lf 1135043456478969976) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 9298122879135705120814) (lf 1810525) (lf 1810525)) (node (lf 16980549813) (lf 1062939682415673380) (lf 16980549813) (lf 16980549813))) (node (node (lf 127005875314855) (lf 783718705078321192) (lf 1071957877390688292) (lf 127005875314855)) (node (lf 11953940561512599404548) (lf 8855301933377975222302) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 918834387998048310) (lf 1876069) (lf 1876069)) (node (lf 9445854497302006923448) (lf 140750642700356) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11142328850567594852366) (lf 963869287243235380) (lf 130854232637520) (lf 11142328850567594852366)) (node (lf 59928820162629) (lf 9150449844055423057960) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899561) (lf 963882478899740748) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244301) (lf 12348145672) (lf 3244301) (lf 3244301)))) (node (node (node (lf 25840603750411) (lf 3490125) (lf 1044943972181000204) (lf 25840603750411)) (node (lf 135802102669479) (lf 1008918477656555596) (lf 9076897092324469669996) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1008900882987483180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13577312605488510992464) (lf 10402529294) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1288081172555022350) (lf 3219847) (lf 1062950677062189076) (lf 1288081172555022350)) (node (lf 4362592311) (lf 8264898036627138740254) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 7379562419573154644020) (lf 8523620447) (lf 8523620447)) (node (lf 69826975162423) (lf 137999850012710) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1333122667058069512) (lf 1116999921246863400) (lf 8560262117887677497380) (lf 1333122667058069512)) (node (lf 1035945575462789314) (lf 8265105202209998159902) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 8265042170506912530496) (lf 15906676933) (lf 15906676933)) (node (lf 9445872513900345131228) (lf 140754334302278) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 16174817455) (lf 963870386754863158) (lf 1108016362565845102) (lf 16174817455)) (node (lf 5436432399) (lf 8855401018067335692328) (lf 5436432399) (lf 5436432399)) (node (lf 16040943819) (lf 9298239994716249522262) (lf 16040943819) (lf 16040943819)) (node (lf 3473695) (lf 90165322481672) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 140748494503944) (lf 90119)) (node (lf 1581229) (lf 1080963977066709046) (lf 7969885260326791331908) (lf 1581229)) (node (lf 7449698319) (lf 9298167911833444024360) (lf 7449698319) (lf 7449698319)) (node (lf 62129722712141) (lf 9150666047623862812768) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3154239495) (lf 3244369) (lf 1062968266563715084) (lf 3154239495)) (node (lf 9076653869361651925142) (lf 1080976068271767619) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 1116987274044571692) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507192107241) (lf 130852286480398) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1581215) (lf 3473789) (lf 1044916484390387732) (lf 1581215)) (node (lf 4228309023) (lf 6420241643651337650206) (lf 4228309023) (lf 4228309023)) (node (lf 1040479) (lf 9150449850652492824628) (lf 1040479) (lf 1040479)) (node (lf 136905775538359) (lf 1062940781927301158) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 128105521160359) (lf 878300894926897196) (lf 8781695104366632828964) (lf 128105521160359)) (node (lf 1646665) (lf 8855446048566051340318) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 7896125303430559924288) (lf 1892455) (lf 1892455)) (node (lf 69826975227999) (lf 129752774836304) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1089541) (lf 3408175) (lf 135252279214088) (lf 1089541)) (node (lf 16308936883) (lf 963875879145463872) (lf 9076861041537218084932) (lf 16308936883)) (node (lf 62128917192777) (lf 783720901618548780) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639757) (lf 91269867290632) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12147925139) (lf 3318163) (lf 1071946878649925646) (lf 12147925139)) (node (lf 1116998273120764072) (lf 1117010366271782998) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 136903762043081) (lf 8855256906177794457646) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577896691) (lf 1130538756333289492) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139809902597) (lf 810737553727979550) (lf 7969876227838769135638) (lf 29139809902597)) (node (lf 175926223028284) (lf 7527055295275178770462) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821469) (lf 8855446060660679245876) (lf 17248821469) (lf 17248821469)) (node (lf 66528306077785) (lf 127555698122856) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15771984011) (lf 1135001672419401772) (lf 8781541983078813581350) (lf 15771984011)) (node (lf 57729259970569) (lf 8855211866882985787432) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 9298239982621621616704) (lf 16040911047) (lf 16040911047)) (node (lf 1157563659344281824) (lf 1130533264412213352) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1006706695) (lf 3473723) (lf 130849266335752) (lf 1006706695)) (node (lf 103916265447573) (lf 105561572532288) (lf 1044953867785797712) (lf 103916265447573)) (node (lf 1098999269854691524) (lf 7896071249239915102252) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9298240007367613317292) (lf 130852286480392) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615985488007) (lf 3309929) (lf 1071965570347876366) (lf 100615985488007)) (node (lf 1564827) (lf 123156242088032) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 9298059828740921819182) (lf 1810587) (lf 1810587)) (node (lf 16980549875) (lf 1130494776941264932) (lf 16980549875) (lf 16980549875))) (node (node (lf 25841275035655) (lf 1008913529518686238) (lf 1153051257046138902) (lf 25841275035655)) (node (lf 614467) (lf 7084369466302363254814) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 864791192469504054) (lf 1876131) (lf 1876131)) (node (lf 136905641238745) (lf 138001863278660) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15906349229) (lf 1080959579020197934) (lf 107764488208452) (lf 15906349229)) (node (lf 1044953874296258756) (lf 9297969753449839362088) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807751488355205487820840) (lf 9298167929425630068808) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3416479) (lf 140753461534830) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4899282953) (lf 3342661) (lf 5368823820) (lf 4899282953)) (node (lf 65424633159703) (lf 1117002671837872200) (lf 1153051261475323992) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 9150503889449974857772) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 131957436268774) (lf 138004547862540) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 153937533648904) (lf 3309941) (lf 140753461166094) (lf 153937533648904)) (node (lf 8389107765) (lf 138549404876924) (lf 8389107765) (lf 8389107765)) (node (lf 761933) (lf 1008901982499110958) (lf 761933) (lf 761933)) (node (lf 66528440377431) (lf 1130537657895387172) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 8486322024707362447522) (lf 900812289283219496) (lf 7969885242734605287460) (lf 8486322024707362447522)) (node (lf 13490495621) (lf 8265042151815214858270) (lf 13490495621) (lf 13490495621)) (node (lf 7852630117) (lf 963870384271835190) (lf 7852630117) (lf 7852630117)) (node (lf 1007723) (lf 972886381565771846) (lf 1007723) (lf 1007723))) (node (node (lf 16040452263) (lf 1080962874132160564) (lf 1098997068683182168) (lf 16040452263)) (node (lf 100344827939109294114947084) (lf 8855337967672552390696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063144) (lf 9150666036628746534988) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408153) (lf 127550328258568) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1044926379994693640) (lf 1204357)) (node (lf 1974441) (lf 1135014320695902262) (lf 1153030369411907652) (lf 1974441)) (node (lf 12322848423588385046542) (lf 1080956278002286632) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 68727060930661) (lf 1135030259856408672) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1543675923) (lf 3293523) (lf 140753461166092) (lf 1543675923)) (node (lf 106115288719541) (lf 1117004870861127756) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401673) (lf 7527082325669036064814) (lf 5973401673) (lf 5973401673)) (node (lf 16175194345) (lf 17181138958) (lf 16175194345) (lf 16175194345))) (node (node (lf 15033958558) (lf 3383707) (lf 9076861015148939018260) (lf 15033958558)) (node (lf 8523341855) (lf 7379472335485979164702) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 8265042163909842763828) (lf 15101321375) (lf 15101321375)) (node (lf 135805995245751) (lf 1130537658029604902) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15637881001) (lf 878307491996762156) (lf 1153051257985663012) (lf 15637881001)) (node (lf 40136939708425) (lf 9150666011339979096094) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 9298077853035035983936) (lf 7047274535) (lf 7047274535)) (node (lf 14093884496544365527102) (lf 138005084799056) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630585349) (lf 3277107) (lf 972885277557686280) (lf 4630585349)) (node (lf 29140480991253) (lf 1008911876090257472) (lf 1062958370958999622) (lf 29140480991253)) (node (lf 1761491) (lf 9150395803058917769260) (lf 1761491) (lf 1761491)) (node (lf 139104396091597) (lf 107762541953032) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2080563219) (lf 3473761) (lf 1044926379994693646) (lf 2080563219)) (node (lf 516147) (lf 1135024762163740739) (lf 516147) (lf 516147)) (node (lf 136904298930377) (lf 7527136368864564609070) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007157) (lf 101165472858134) (lf 2007157) (lf 2007157))) (node (node (lf 88255274414894044026257412) (lf 864780749256523806) (lf 1153030366324899862) (lf 88255274414894044026257412)) (node (lf 1581247) (lf 9150368773764572102686) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 9150666023434607001652) (lf 942181) (lf 942181)) (node (lf 1693419988130267224) (lf 130854233006190) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 59926403964941) (lf 107213927465004) (lf 1071947978161913894) (lf 59926403964941)) (node (lf 57730333745161) (lf 7084333443002902364200) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 1135012667670364224) (lf 15503777959) (lf 15503777959)) (node (lf 1157561459784024256) (lf 140754334580840) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 1071975465952673800) (lf 1543626759)) (node (lf 134702591025301) (lf 918844288233209928) (lf 1108004263508508752) (lf 134702591025301)) (node (lf 1098999269451923604) (lf 9298023798844391161900) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 62129856929839) (lf 135250333057032) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 819742003734659206) (lf 3244397) (lf 127550328799246) (lf 819742003734659206)) (node (lf 2056371) (lf 1117024657037197379) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 8855355985369596788782) (lf 1826971) (lf 1826971)) (node (lf 16980582645) (lf 891802896575283236) (lf 16980582645) (lf 16980582645))) (node (node (lf 88858040197222780681601030) (lf 1134996726899245086) (lf 8707610890496253411364) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 8855256897381701435422) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 9150485880549023481910) (lf 1892515) (lf 1892515)) (node (lf 141303956185273) (lf 1062957274601717828) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 61026049810471) (lf 95668451393582) (lf 972886383511928902) (lf 61026049810471)) (node (lf 630859) (lf 7896026211044618059816) (lf 630859) (lf 630859)) (node (lf 108807751488355205353373736) (lf 1080973870188331080) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3547567) (lf 140754334695542) (lf 3547567) (lf 3547567)))) (node (node (node (lf 111062084173963) (lf 3293511) (lf 90165322481676) (lf 111062084173963)) (node (lf 11437512780695877238806) (lf 109962102554696) (lf 8781713156148537688168) (lf 11437512780695877238806)) (node (lf 122610110881943) (lf 8855401020266358947884) (lf 122610110881943) (lf 122610110881943)) (node (lf 131957436235950) (lf 90170355646478) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1269899) (lf 3309943) (lf 828752501322055700) (lf 1269899)) (node (lf 12953559221) (lf 6420223629252828135454) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 9298276001523035996206) (lf 16980386013) (lf 16980386013)) (node (lf 69827109511223) (lf 140754334023716) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1384489) (lf 918841537642201128) (lf 972867685371740196) (lf 1384489)) (node (lf 1630279) (lf 900806795349000222) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1008906380545622070) (lf 7852564517) (lf 7852564517)) (node (lf 2072701) (lf 1062958374113345606) (lf 2072701) (lf 2072701))) (node (node (lf 11745468585) (lf 98966986276916) (lf 1071984267011932264) (lf 11745468585)) (node (lf 1062970472097464516) (lf 7896125290236420390952) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9150666052578913616040) (lf 1117004866230616140) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440925) (lf 101165002031112) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3375401) (lf 107764488110088) (lf 1204359)) (node (lf 3691421747) (lf 900825489529700416) (lf 1071964470836330564) (lf 3691421747)) (node (lf 6510223437) (lf 6715398563727063498796) (lf 6510223437) (lf 6510223437)) (node (lf 68726792429645) (lf 1135043453995942008) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10134659219) (lf 3424599) (lf 1071939182068416526) (lf 10134659219)) (node (lf 136901614297257) (lf 112161125810252) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120967257) (lf 9150395804158429397038) (lf 8120967257) (lf 8120967257)) (node (lf 17248952557) (lf 747682760227078164) (lf 17248952557) (lf 17248952557))) (node (node (lf 352291) (lf 3506559) (lf 738672807629848598) (lf 352291)) (node (lf 12819292335) (lf 8855211861385427648542) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 7896125296833490157620) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1117028513516011702) (lf 107764488822852) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 7181017131) (lf 963864884029186092) (lf 972878685722574886) (lf 7181017131)) (node (lf 57730333745223) (lf 1116979577463177246) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 9150548936441364922432) (lf 7986798663) (lf 7986798663)) (node (lf 141304224751809) (lf 17181925456) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483200005) (lf 3506485) (lf 108857020432392) (lf 2483200005)) (node (lf 11363464594523139899412) (lf 1080971125838446656) (lf 8781623065464292442182) (lf 11363464594523139899412)) (node (lf 16309182611) (lf 7527091331768779194412) (lf 16309182611) (lf 16309182611)) (node (lf 139104127590573) (lf 10402529288) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838725143) (lf 3162467) (lf 127555697704974) (lf 5838725143)) (node (lf 11585104751533025017898) (lf 1080987066810892384) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 761931) (lf 9150449847353957941294) (lf 761931) (lf 761931)) (node (lf 68727597867061) (lf 1044920335768289302) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125906229436549) (lf 900806791725080606) (lf 140747555340310) (lf 125906229436549)) (node (lf 17248559293) (lf 7379508364282998194206) (lf 17248559293) (lf 17248559293)) (node (lf 942187) (lf 1135006070600597556) (lf 942187) (lf 942187)) (node (lf 141303956300009) (lf 135252279517302) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11068532857727317475340) (lf 878307492130979886) (lf 1153040263003439142) (lf 11068532857727317475340)) (node (lf 99135754527527676485877768) (lf 8855220874082240544808) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454227529) (lf 918844283602698312) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195139) (lf 1108015261108060268) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 1099005860212703240) (lf 4764917767)) (node (lf 9002857885867424759972) (lf 1008916274136809507) (lf 140753058463824) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 8265042159511796252716) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826572574767) (lf 137998641561612) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870386419851398) (lf 3408241) (lf 17180524558) (lf 963870386419851398)) (node (lf 9224227824150015983770) (lf 1135039060579942512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 8265105211006091182126) (lf 2056395) (lf 2056395)) (node (lf 16712114357) (lf 972867689868099620) (lf 16712114357) (lf 16712114357))) (node (node (lf 100617059377319) (lf 89620801896478) (lf 972878685588357156) (lf 100617059377319)) (node (lf 11953832472922519257092) (lf 7527136360068471586846) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990851) (lf 8265060179407863906358) (lf 1990851) (lf 1990851)) (node (lf 9445854497302812360888) (lf 1130537660042870852) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11142112669538808283150) (lf 864790088998453300) (lf 118759604551760) (lf 11142112669538808283150)) (node (lf 1053954476615417994) (lf 7896071247040891846696) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835915945) (lf 8855401037858544992332) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293449) (lf 127550328242184) (lf 3293449) (lf 3293449)))) (node (node (node (lf 5167489029) (lf 3539273) (lf 972885277557686284) (lf 5167489029)) (node (lf 105015777091751) (lf 963882481382768716) (lf 1153052362060709992) (lf 105015777091751)) (node (lf 135804116066455) (lf 8855446056262632734764) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129856946257) (lf 138001863180302) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 156136825651212) (lf 3449251) (lf 882806691967041556) (lf 156136825651212)) (node (lf 16980091053) (lf 7379454321087469649950) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 8264961099116549947444) (lf 1826911) (lf 1826911)) (node (lf 69826975260727) (lf 891803996086911014) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 57727112224777) (lf 1080956280485314600) (lf 1098968476817162276) (lf 57727112224777)) (node (lf 127008023060679) (lf 9150503881753393463326) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 1135007170112225334) (lf 15638241477) (lf 15638241477)) (node (lf 14020088513050138345532) (lf 1130537660177088582) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1433769) (lf 878307492667850806) (lf 1108015263054217324) (lf 1433769)) (node (lf 1062970472097464516) (lf 9298077839840896450600) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960235) (lf 9298167937122211463254) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 1062931982679457800) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597579) (lf 3391789) (lf 127555697704968) (lf 1597579)) (node (lf 7717969971) (lf 918839888039215168) (lf 8707836088069808390212) (lf 7717969971)) (node (lf 7584096337) (lf 8264925065921484406828) (lf 7584096337) (lf 7584096337)) (node (lf 110016382146554406048989228) (lf 85222083428360) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1220629) (lf 3391835) (lf 90165322481678) (lf 1220629)) (node (lf 864792845495992488) (lf 1008923970718318659) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14564384969) (lf 7379517380278345973806) (lf 14564384969) (lf 14564384969)) (node (lf 7986913395) (lf 972862741596012564) (lf 7986913395) (lf 7986913395))) (node (node (lf 1400995) (lf 136350381572163) (lf 101165136740374) (lf 1400995)) (node (lf 1581121) (lf 6641611579735509680158) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098192) (lf 918833288486420532) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2039929) (lf 12349300816) (lf 2039929) (lf 2039929))) (node (node (lf 11611234443) (lf 1080958479508570156) (lf 1098979475289178150) (lf 11611234443)) (node (lf 57729796874309) (lf 7379472340983537303592) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 9150593972437638709312) (lf 16577798375) (lf 16577798375)) (node (lf 141303956250849) (lf 1071975468972752984) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13221666949) (lf 3506487) (lf 140750776483848) (lf 13221666949)) (node (lf 101716973740197) (lf 1135012667535679552) (lf 9003056051943247773766) (lf 101716973740197)) (node (lf 14564237461) (lf 9297978762848117375020) (lf 14564237461) (lf 14564237461)) (node (lf 9298240007368016167084) (lf 127553751547912) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47832447049751) (lf 3342691) (lf 1044942872669356046) (lf 47832447049751)) (node (lf 1548443) (lf 1117015865977405536) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 7896107279136445759534) (lf 1827037) (lf 1827037)) (node (lf 13724918087124272316468) (lf 1098963531296833558) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 8412526037914533249156) (lf 963859941058854942) (lf 1153049058022850582) (lf 8412526037914533249156)) (node (lf 2105537) (lf 8855247890182446678046) (lf 2105537) (lf 2105537)) (node (lf 1892581) (lf 8265006136212335362102) (lf 1892581) (lf 1892581)) (node (lf 136905775325369) (lf 891820488761327684) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15906218155) (lf 963865983540813870) (lf 8781713119864653971494) (lf 15906218155)) (node (lf 128107668906181) (lf 7084360464600666636328) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 9298122893429356281928) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293443) (lf 1099009161364930670) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 140753326931976) (lf 13356032135)) (node (lf 9002857885867424645268) (lf 1080973869248479299) (lf 140753461166160) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 900814491930394668) (lf 65426780905495) (lf 65426780905495)) (node (lf 7449960495) (lf 138001863180300) (lf 7449960495) (lf 7449960495))) (node (node (lf 5972877321) (lf 3178869) (lf 1071984262045827086) (lf 5972877321)) (node (lf 532541) (lf 1135043453861691459) (lf 532541) (lf 532541)) (node (lf 6510321741) (lf 963865986225324078) (lf 6510321741) (lf 6510321741)) (node (lf 16443547829) (lf 1130533259848810532) (lf 16443547829) (lf 16443547829))) (node (node (lf 100617059360903) (lf 864783498371137576) (lf 1107986674409717796) (lf 100617059360903)) (node (lf 13758963909) (lf 9150449838557864919070) (lf 13758963909) (lf 13758963909)) (node (lf 7315726437) (lf 8265105215404137693238) (lf 7315726437) (lf 7315726437)) (node (lf 9445854496202495295672) (lf 140754334285892) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11142328850567594819598) (lf 963869282075697204) (lf 134152767570000) (lf 11142328850567594819598)) (node (lf 44535388872717) (lf 864783495888109608) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 8855446073854818779212) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293453) (lf 107756703039496) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2080497675) (lf 3359055) (lf 118753162035212) (lf 2080497675)) (node (lf 135802102669463) (lf 1008918473160097859) (lf 1153056760375722092) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 9150666019036560490540) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1657386792662171752) (lf 16844980238) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1288081174635470870) (lf 3375485) (lf 1071957876316946452) (lf 1288081174635470870)) (node (lf 4362592303) (lf 8855193846986918133790) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 7527136372163099492404) (lf 6510338079) (lf 6510338079)) (node (lf 69826975031351) (lf 972868789379727398) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11342766245) (lf 1134999476013858856) (lf 8707836070477622345764) (lf 11342766245)) (node (lf 963880284776317062) (lf 8855401012569777553438) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 8855337980866691924032) (lf 15906676901) (lf 15906676901)) (node (lf 9445872513900345131196) (lf 118757658394704) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1974447) (lf 963870381587324982) (lf 140753461772398) (lf 1974447)) (node (lf 7449747527) (lf 9298122875837170237480) (lf 7449747527) (lf 7449747527)) (node (lf 16040943787) (lf 1080981566769725526) (lf 16040943787) (lf 16040943787)) (node (lf 3490079) (lf 972867685371379720) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548871) (lf 3260709) (lf 101166210138120) (lf 548871)) (node (lf 16174817453) (lf 1116992774085738550) (lf 8560181070686570725444) (lf 16174817453)) (node (lf 6375923727) (lf 1008898683964227624) (lf 6375923727) (lf 6375923727)) (node (lf 62129722712109) (lf 9298240000213807661152) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 3154370575) (lf 3293521) (lf 1071975465952673804) (lf 3154370575)) (node (lf 9076626847213796245654) (lf 1080976073842098252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 1135001672554086444) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303419363565) (lf 138004682096654) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1843359) (lf 3506557) (lf 1062930883168305172) (lf 1843359)) (node (lf 8523341879) (lf 6641602572536254922782) (lf 8523341879) (lf 8523341879)) (node (lf 778271) (lf 9298023803242437673012) (lf 778271) (lf 778271)) (node (lf 136905775440087) (lf 1130533259983028262) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12416524453) (lf 864785690750451747) (lf 1153049058962374692) (lf 12416524453)) (node (lf 44535120453701) (lf 9150593953745941037086) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 8265060184905422045248) (lf 7449944167) (lf 7449944167)) (node (lf 14093884496544902529118) (lf 138004547862608) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 872488965) (lf 3457327) (lf 17181376520) (lf 872488965)) (node (lf 16308953267) (lf 963877535526600768) (lf 1153052359644790852) (lf 16308953267)) (node (lf 12396716473473078755400) (lf 7084360466799689891884) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104127639725) (lf 137999849668616) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12147925125) (lf 3375457) (lf 140748494503950) (lf 12147925125)) (node (lf 516157) (lf 1117010363385823299) (lf 516157) (lf 516157)) (node (lf 15101272265) (lf 9297978763947629002798) (lf 15101272265) (lf 15101272265)) (node (lf 16443662547) (lf 140747421474836) (lf 16443662547) (lf 16443662547))) (node (node (lf 88253503491431971867082756) (lf 810734798842003486) (lf 891795194960723990) (lf 88253503491431971867082756)) (node (lf 21475369022) (lf 7895990176750040891422) (lf 21475369022) (lf 21475369022)) (node (lf 17248821465) (lf 9150593965840568942644) (lf 17248821465) (lf 17248821465)) (node (lf 1693419988264583272) (lf 138004280049768) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8633859947400709554314) (lf 1135014320024813612) (lf 972868784883367974) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 9150359772062875484200) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 1080969472141819968) (lf 16040911015) (lf 16040911015)) (node (lf 1157563659344281792) (lf 1071984265065775208) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 17180524552) (lf 1543577607)) (node (lf 134702859493557) (lf 107215269642304) (lf 1062968266563715152) (lf 134702859493557)) (node (lf 990910679371776148) (lf 8265006130714777223212) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1957999) (lf 138004682096648) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532423) (lf 3342697) (lf 1107994367903711246) (lf 118208171532423)) (node (lf 2056383) (lf 123153758814275) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 900815591442022446) (lf 1827027) (lf 1827027)) (node (lf 139104664576181) (lf 101166076878884) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 56628003282983) (lf 1080953531370700830) (lf 828753601907441700) (lf 56628003282983)) (node (lf 680003) (lf 7379517371482252951582) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 7896107283534492270646) (lf 1925351) (lf 1925351)) (node (lf 136905641238713) (lf 972885282054144068) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 130304812884133) (lf 1135002774548742190) (lf 972885284000301124) (lf 130304812884133)) (node (lf 127557845983430) (lf 810740300359565352) (lf 127557845983430) (lf 127557845983430)) (node (lf 108807456308923179341512744) (lf 1008916276150272072) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3449251) (lf 140753461272686) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152082650513412) (lf 3162439) (lf 118753161494540) (lf 9740205152082650513412)) (node (lf 11437260579116744491030) (lf 1135017068199903304) (lf 9003083083436616695896) (lf 11437260579116744491030)) (node (lf 103367511432038389123694614) (lf 9298077842039919706156) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1080995317913796782) (lf 138004682096652) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 153937533632520) (lf 3162487) (lf 828744804740546580) (lf 153937533632520)) (node (lf 499757) (lf 138546921832515) (lf 499757) (lf 499757)) (node (lf 1024093) (lf 9150666020136072118318) (lf 1024093) (lf 1024093)) (node (lf 66528440377399) (lf 1107975678689460260) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 8486285992611741450374) (lf 900827139132686376) (lf 8560181053094384680996) (lf 8486285992611741450374)) (node (lf 15369609413) (lf 8855337962174994251806) (lf 15369609413) (lf 15369609413)) (node (lf 7315693637) (lf 8855446061760190873654) (lf 7315693637) (lf 7315693637)) (node (lf 2072827) (lf 1130522267014070342) (lf 2072827) (lf 2072827))) (node (node (lf 16040583343) (lf 1135006073083625524) (lf 1108004267937939544) (lf 16040583343)) (node (lf 100344827939107644646129676) (lf 9150485872852442087464) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8855486620552901755048) (lf 9298239989218691383372) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424537) (lf 129749619949576) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1062940778772611080) (lf 1335429)) (node (lf 1974465) (lf 100066497904694) (lf 972885277557784644) (lf 1974465)) (node (lf 12322920488879407054862) (lf 9298275998224501112872) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68727060930637) (lf 9298276037806919712880) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3422724115) (lf 3342675) (lf 738672804676943886) (lf 3422724115)) (node (lf 101717107974313) (lf 1135019267223158860) (lf 101717107974313) (lf 101717107974313)) (node (lf 8120901719) (lf 7896017207143898185774) (lf 8120901719) (lf 8120901719)) (node (lf 17248952559) (lf 17181925390) (lf 17248952559) (lf 17248952559))) (node (node (lf 1335331) (lf 3408255) (lf 1153051256911921172) (lf 1335331)) (node (lf 12953575607) (lf 7527046288075924013086) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 8855337974269622157364) (lf 14967038111) (lf 14967038111)) (node (lf 135805189939383) (lf 1130538757541249062) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1044936279962468516) (lf 900827139401121836) (lf 1153052357497307172) (lf 1044936279962468516)) (node (lf 48933703852103) (lf 9298239963929923944478) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986864231) (lf 918839885556187200) (lf 7986864231) (lf 7986864231)) (node (lf 115457101795695841518534718) (lf 138005219033168) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 1044942872669356040) (lf 1409392645)) (node (lf 64324987412517) (lf 1008913531800387648) (lf 140750776565830) (lf 64324987412517)) (node (lf 1990867) (lf 9297969755648862617644) (lf 1990867) (lf 1990867)) (node (lf 139104396091565) (lf 138001863180296) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838659603) (lf 3490145) (lf 1071947978161569806) (lf 5838659603)) (node (lf 516139) (lf 1135024766928781398) (lf 516139) (lf 516139)) (node (lf 1117015867454570696) (lf 7896071250339426730030) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727597867123) (lf 138001058545686) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99517413531813) (lf 864777994370547742) (lf 972859988790345750) (lf 99517413531813)) (node (lf 17248559295) (lf 9297942726354516951070) (lf 17248559295) (lf 17248559295)) (node (lf 827459) (lf 9298239976024551850036) (lf 827459) (lf 827459)) (node (lf 141303956300021) (lf 138004682702958) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 59926403915789) (lf 864786790262095907) (lf 140748629082150) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 7379481348182792060968) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 7896125307828606435400) (lf 1908841) (lf 1908841)) (node (lf 9482761497348356702400) (lf 1071986464089030764) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 140751984590856) (lf 2617368583)) (node (lf 103915996881045) (lf 963880277192015907) (lf 140751984590928) (lf 103915996881045)) (node (lf 1098999269854576788) (lf 864785694911365164) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 69826572574823) (lf 138005219033096) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 963857191810515078) (lf 3309933) (lf 129749620490254) (lf 963857191810515078)) (node (lf 1400987) (lf 1117024662070427760) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 9150503890549486485550) (lf 1728715) (lf 1728715)) (node (lf 139104933028021) (lf 1130512369127571492) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88859811084653856798556166) (lf 1134993975838007326) (lf 1153012775078117412) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 9297978755151535980574) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 9298059833138968330294) (lf 1990891) (lf 1990891)) (node (lf 141303956054201) (lf 1130533261996294212) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 61026049810447) (lf 95665967882286) (lf 1044943977549987910) (lf 61026049810447)) (node (lf 15772262603) (lf 8264961092519480180776) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803303) (lf 9298276015816687157320) (lf 136905372803303) (lf 136905372803303)) (node (lf 3383707) (lf 939622408) (lf 3383707) (lf 3383707)))) (node (node (node (lf 3020005387) (lf 3342663) (lf 91264834125836) (lf 3020005387)) (node (lf 11437512784544503480342) (lf 109959619084355) (lf 9076861061328427384936) (lf 11437512784544503480342)) (node (lf 135804250415303) (lf 9150548925446248644652) (lf 135804250415303) (lf 135804250415303)) (node (lf 131407344877742) (lf 137999849668622) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 156134677839884) (lf 3342711) (lf 738671708118220820) (lf 156134677839884)) (node (lf 16980123837) (lf 6641584558137745408030) (lf 16980123837) (lf 16980123837)) (node (lf 1810637) (lf 1116988373556199470) (lf 1810637) (lf 1810637)) (node (lf 66528440279127) (lf 101166211096614) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 22542605918217) (lf 963862685005930536) (lf 1044925280483409956) (lf 22542605918217)) (node (lf 5839069255) (lf 7896125284738862252062) (lf 5839069255) (lf 5839069255)) (node (lf 6778560549) (lf 9150666024534118629430) (lf 6778560549) (lf 6778560549)) (node (lf 68727329366109) (lf 1130533262130511942) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12953444525) (lf 98964502765620) (lf 140753059119208) (lf 12953444525)) (node (lf 120960038027460) (lf 8265060171711282511912) (lf 120960038027460) (lf 120960038027460)) (node (lf 1925227) (lf 1135019264740130892) (lf 1925227) (lf 1925227)) (node (lf 3473693) (lf 1044916484389896200) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 108863999754248) (lf 1335431)) (node (lf 3557187603) (lf 900825483422752832) (lf 1107993268392165444) (lf 3557187603)) (node (lf 7583965261) (lf 7084333445201925619756) (lf 7583965261) (lf 7583965261)) (node (lf 68726792429613) (lf 16844423176) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12013707411) (lf 3490135) (lf 747687700647411726) (lf 12013707411)) (node (lf 136902151184565) (lf 112158642372675) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120901705) (lf 9297969756748374245422) (lf 8120901705) (lf 8120901705)) (node (lf 17248952553) (lf 101165472841748) (lf 17248952553) (lf 17248952553))) (node (node (lf 417827) (lf 3539327) (lf 8707601875600417259542) (lf 417827)) (node (lf 12819292319) (lf 9150359766565317345310) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348696) (lf 8265060178308352278580) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9150697582724241866934) (lf 138001864130628) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154468875) (lf 1008900880973791267) (lf 1044936279760633894) (lf 3154468875)) (node (lf 48933166964745) (lf 1134993975972691998) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 9298122889031309770816) (lf 7986798631) (lf 7986798631)) (node (lf 141304224686305) (lf 1044953871208480856) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 972886377069330440) (lf 4630683653)) (node (lf 11363716799950764785700) (lf 1116998271643877440) (lf 1153040265150922822) (lf 11363716799950764785700)) (node (lf 14564352197) (lf 7896026213243641315372) (lf 14564352197) (lf 14564352197)) (node (lf 130307497500845) (lf 16844980232) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838659591) (lf 3195235) (lf 17181376526) (lf 5838659591)) (node (lf 1564861) (lf 1080987063388209219) (lf 1564861) (lf 1564861)) (node (lf 1007709) (lf 9298023799943902789678) (lf 1007709) (lf 1007709)) (node (lf 66528306044981) (lf 1062934734277804054) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 6641602578041397330052) (lf 900827138461597726) (lf 8560262110191096102934) (lf 6641602578041397330052)) (node (lf 1581241) (lf 7527082316872943042590) (lf 1581241) (lf 1581241)) (node (lf 876611) (lf 7379562420672666271798) (lf 876611) (lf 876611)) (node (lf 141303956299961) (lf 138005219573878) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11068532865973856059404) (lf 900827139535339566) (lf 8707908129171172032550) (lf 11068532865973856059404)) (node (lf 119310502125765) (lf 9150368779262130241576) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500738633) (lf 8265105225299742343240) (lf 66527500738633) (lf 66527500738633)) (node (lf 3219847) (lf 1130538762238869612) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 140753058463752) (lf 4765048839)) (node (lf 9002857885867424759956) (lf 1008916274136809539) (lf 1071986461069115472) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 8855337969871575646252) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584210991) (lf 137999849668620) (lf 7584210991) (lf 7584210991))) (node (node (lf 7896026205551422750854) (lf 3457393) (lf 1044953867785797646) (lf 7896026205551422750854)) (node (lf 1548349) (lf 131952335110256) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 8855401021365870575662) (lf 1663131) (lf 1663131)) (node (lf 16980549861) (lf 1044925283906158628) (lf 16980549861) (lf 16980549861))) (node (node (lf 127005338443943) (lf 86869874860062) (lf 1044936279626416164) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 7896071241543333707806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 8855355989767643299894) (lf 1990819) (lf 1990819)) (node (lf 9445854497302812229816) (lf 1130538759554515012) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11142328850567594852390) (lf 918833285130903604) (lf 127555697705040) (lf 11142328850567594852390)) (node (lf 1679437) (lf 8265006128515753967656) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 9150548943038434689100) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326217) (lf 90162369511432) (lf 3326217) (lf 3326217)))) (node (node (node (lf 5167751181) (lf 3391821) (lf 140750642249740) (lf 5167751181)) (node (lf 105015777091735) (lf 963882476215304259) (lf 9076870070726705397868) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 9150593961442522431532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129856913489) (lf 108862053597198) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1279072875734794252) (lf 3539321) (lf 101165002522644) (lf 1279072875734794252)) (node (lf 1135012671898681516) (lf 7527028273677414498334) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510338135) (lf 8855256909476329340980) (lf 6510338135) (lf 6510338135)) (node (lf 65428660084791) (lf 1130512369261789222) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1333088032240467976) (lf 1080971124227833896) (lf 1107975676206120996) (lf 1333088032240467976)) (node (lf 118210990497927) (lf 9298077834343338311710) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 7527172407557188288576) (lf 15638241445) (lf 15638241445)) (node (lf 114852565098911132447113276) (lf 1130538759688732742) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 16174669993) (lf 900819985864613942) (lf 140753327554668) (lf 16174669993)) (node (lf 129757137707204) (lf 918826691416653864) (lf 129757137707204) (lf 129757137707204)) (node (lf 15906726091) (lf 1008923972731666518) (lf 15906726091) (lf 15906726091)) (node (lf 3408159) (lf 101166075904008) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335443) (lf 3457325) (lf 129754720993288) (lf 1335443)) (node (lf 92487031301390908245950482) (lf 918839882200670272) (lf 8781623064364780814404) (lf 92487031301390908245950482)) (node (lf 53331750395977) (lf 8855220876281263800364) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824868412175078228012) (lf 85222217662472) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 172051) (lf 3440987) (lf 972867685371379726) (lf 172051)) (node (lf 1116998273120780468) (lf 1008923977362178134) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16711885015) (lf 7527091332868290822190) (lf 16711885015) (lf 16711885015)) (node (lf 7852679251) (lf 1044920335634071572) (lf 7852679251) (lf 7852679251))) (node (node (lf 1466531) (lf 756694358199435294) (lf 972878684648833046) (lf 1466531)) (node (lf 175926223028284) (lf 6715398556030482104350) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321433) (lf 8265105214304626065460) (lf 15101321433) (lf 15101321433)) (node (lf 66528440393833) (lf 16845832272) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15772000427) (lf 1080971124496269356) (lf 1107986674543935526) (lf 15772000427)) (node (lf 44535120437257) (lf 7527046293573482151976) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 9298167925027583557696) (lf 15638257863) (lf 15638257863)) (node (lf 141303956250817) (lf 1130538760896692312) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 118753162035208) (lf 13221798021)) (node (lf 101716973740181) (lf 1135014321366990912) (lf 1153049061244076102) (lf 101716973740181)) (node (lf 16443449493) (lf 819749698637578284) (lf 16443449493) (lf 16443449493)) (node (lf 8855504637150434525356) (lf 138004279394312) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488019) (lf 3178857) (lf 108857020432398) (lf 100615985488019)) (node (lf 2056381) (lf 1135030259721961539) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 8265042160611307880494) (lf 1810643) (lf 1810643)) (node (lf 13724936103172250566708) (lf 1107970730551590934) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 8412526040113556504708) (lf 963857187447791646) (lf 8781713111068560949270) (lf 8412526040113556504708)) (node (lf 1597507) (lf 9150395795362336374814) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 8855301946572114755638) (lf 1925349) (lf 1925349)) (node (lf 141303956283625) (lf 1130512371275055172) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 130303739125925) (lf 1008901984982138926) (lf 9076861025044543668262) (lf 130303739125925)) (node (lf 1044953874296258756) (lf 7379508369780556333096) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129453998121) (lf 963880279876485192) (lf 62129453998121) (lf 62129453998121)) (node (lf 3318163) (lf 1130537662861443182) (lf 3318163) (lf 3318163)))) (node (node (node (lf 108862792450183) (lf 3227973) (lf 140753461166088) (lf 108862792450183)) (node (lf 1499191) (lf 1080973874818842696) (lf 8781695132953935151192) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 7896125292435443646508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523735143) (lf 16844980236) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972860937) (lf 3195253) (lf 140753058463758) (lf 5972860937)) (node (lf 8389140541) (lf 1135043458626453624) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 8855446057362144362542) (lf 8389402717) (lf 8389402717)) (node (lf 9298276040563618513076) (lf 1071946881670430756) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 127005875364007) (lf 864783491928686632) (lf 140749837729828) (lf 127005875364007)) (node (lf 125907840344261) (lf 9298023791147809767454) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 8855401025763917086774) (lf 7852597349) (lf 7852597349)) (node (lf 2056315) (lf 108862053679174) (lf 2056315) (lf 2056315))) (node (node (lf 11745452199) (lf 1008905279020490804) (lf 17181376592) (lf 11745452199)) (node (lf 59928820162573) (lf 7527172394363048755240) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789159081) (lf 9150593979034708475980) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162383) (lf 108856348885000) (lf 3162383) (lf 3162383)))) (node (node (node (lf 3154239499) (lf 3408207) (lf 127550328799244) (lf 3154239499)) (node (lf 135801968320663) (lf 1008918479804039244) (lf 1153055660998295662) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 9298239971626505338924) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1657386792662171728) (lf 127553751547918) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1288081174635470862) (lf 3391869) (lf 1098979474081218580) (lf 1288081174635470862)) (node (lf 4362592287) (lf 9150341752166807830558) (lf 4362592287) (lf 4362592287)) (node (lf 778327) (lf 7896071253637961613364) (lf 778327) (lf 778327)) (node (lf 113039213253971786519593046) (lf 1130522264866586662) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 128104447402149) (lf 1135014319756378152) (lf 8781623046772594769956) (lf 128104447402149)) (node (lf 1035937878814244998) (lf 9150548917749667250206) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 9150485886046581620800) (lf 16443547845) (lf 16443547845)) (node (lf 9445872513900345000124) (lf 138003205521488) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12953428137) (lf 963877534855512118) (lf 140753864425588) (lf 12953428137)) (node (lf 5436399631) (lf 963862687690440744) (lf 5436399631) (lf 5436399631)) (node (lf 9224444023324234301610) (lf 9298276023513268551766) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522847) (lf 1044925280483049480) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p37085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ffc39d859d04fa50029fdc59902260d0c3e987d70faa23ec42588a5116e21bc4088373029e11440e593fb0e2d50060c68be7078215d42f2820f05454ffe8b1916d009645dc9fa93fd90ce23e43e893daa7f7153c34d86690a7617c48b953f9a67e4fde06e9114a7eb0d0c2ca845306e54fce0f2933aa7e31cd48bc53ef8d3a1c029f6c527095d4f869f084aea7d7037c87753e9a5f621a29f3c33705454f964528810a7c713241f653e18a4e45e29efc5a325ba4f762a78666a7b74f3403353d98aba1722236c54f0cdd11a6236846909b14f5e2e493d5a6da22fa23fc3410ad60d6223ec47d098e11fa986c05d26194f4e216847aa7a3099402953cf870a0edc2e4856122c14f36015802720d94f2e2ca845d06e50a2645287d4850f0a1c1608288a79315cc3a385e8a78f0134034800880a7044c02947e191d21f829e2c47107014f0e006800b01994f0600580ce80a71634029815086f71a94399871684bb0d2c1bd425984ba0ae412c52f980ba4be2617c0d51a0e0ba461340d585be0b6416d8c2e81a3035400a80d08c8b025405446418c8a14fc32053bf89d60fda9dec905103f236440f482190b220829ddc58b0b914ee60c981daa76f160c09f4439887213629dac6a50afe1b7a9d9c31505014ec604a80cea75f14f49d6c53f0ccd4eae8eb91db0ce647629d4d249248a19cc92352ad83b61d8c95653a59096231a40ed3a510394e9e2bd92e68253044401881af02511c663b387a88e2b1c542a48718a74b240448753a3922e212615a885910914e86135939f922220ee47a883aa73b1c4c388827f08f14e6e21786aaa73302a422448df90d223ec46f5397847e02a29cac11d033a008a9c9ce490e4238e29c8c0170ab14e3e0f38666a71b1f4c033538b8686015c1b95389900e238e46888e2a70f088416a53858236169c2ac5383916a1f42401c06710064e0647d87d2a6ff22d445f4887914a221a9bec06710ce23e43e8537b87560e4471952a58ec24a92354c5590ed21aa426c480d8686044c406886702a21bc41b953798b3617929bbc2b5109a243441f537582224bb409648ff894e1eba3e2c8ff0f8a22a428b537385fa0c8a479c2dd06451f1e3e388f2a6e30d041ab536f90024db647c8866a6d7131426b83eea6d3044409447718ec21dc2353c7690d4d4d9e1a08561073a0d5a402c7db10091a9e35384d8a6cb15841d085c8a6c71b6c3bf5361a69e145a9afc4ef06ba0fba9aec305016603f29adc309010e03fa9acc2fd265d4d5e36b86c50ab14d563b186eb0f0d4d4e17486190ee94d4628c934f864a4d3645788b110a94d2e3b384f10d9a1e0a9a4c4e30c1e4a929a3d2ef0ff11e062798780a68b1074329925c8f6f00243db87b48707016c1c153438a321e349a0d295114d1f9e47a87e687070d2c23a85a907054cfe08d8279030a05a299ec56302514cee08d85a10306059a99cc7010a5a172299bc5730bc94cd627783f2a6671b543ac533184420a0a997c2df06494cb604a80d2a6570d2408c803f00454ca621684d88f7f1efc47253279d0e3a1426c5325a6422302991c583007e0daa990c8fb10054c7e115829ea63b167c989480b812e0b523e1c7c3101501b6076806c83bf078c0ef82d4a6374bac1ac489991a222621bec34b06f94c4e1a5837ea61b0d2c98947f5a61a1fd298cc40d262f1f243fd52ab8afa18fa440d2ab11014c562fa8664a62716b41bf53118b5605a2987c09501994c3648688a6a617153c36f530989de111a983c34b07054c169788518a6070d2c2d6838282d7046c2d6816aa60310b422647db91d21f6a43ec90d10f9233647488cca5ff13ac1f752fd8ece1e0297dc8fb10b94be62d68168a5ef2334474885e9123243444852f58fd622a23e4c7c911014bce480881ca5e34a8445448979162225a977c7c7112920f644b88b110794bb643188a510114a4e29d929310b54bae42e88fb11814ba635a82e50ee54b9e2fa863ca5cb242c33f4903906623d448145ed8a7a1c4a2f5c5eb0a7a17b2971c5490a9e1992970c53d0a7e199296fc7cb120d4b762d18712a5b7194c96a86811217242c48688d2a5b3029c1b4844e91af1f2446b52b985ce4ae296bd29511f94b563b185050ca61e1a965c2e325954b4e14582c903d54b4608e811f05a94a463b1865325214b3e3b382f50c721e0a966c5bd0d014ac63b092b0a5971d8427386b50ee54b2617d92b2a58f213c3f5c9010fd54b1695a8320a587213c418c90110614b061a6834f09b14a8e9518682a57f02743568448a57b016c1bf52bb8c2206da95cc4e70c221dd20cdc22103360bc416a52b789ce03ca95ad2a1109d1f3e3e7889108c54ace10a826aa563139c3b952af900222d647c880c8cdb1fc4193466b8cd6151c336485786421f363e6885690571f3441547b38f6622d429d52ada5521e32955c8d912254aa6489882791b2209a411c90d10454a9e2168448a54b19fc3ba92a391aa4a8648088fea5371d8c94d529f909a4a7648687f4a537141c329830d0f1a4a6607f9297922a1ff645887fca52b2434485529391f222d2948c3010a0a1e34947c3250fe3242c486884c8f971f2c3f8528d883a0ca627c8518864f0ca41538326a517138416e80f2a51313f417f80fca50f195c3405285879e0fb228ec41d082a379228dc51d0962146a941c2fb064d) (ReplayFast.packedGroup 6 0x96a9e2d16d22c64fd4204917722e6167434693c4a84307a402f541f8d4a1c420f4cffb00b24454a14909d00b244548a981850b42458c021801708e61d4406c90ef03d20d0c13d8311a2ee4f2ca0c886883d33b4c76882a10546059411f824506220b540f4840922e5506647d885d282f1974a02408b81163fea227c11b25f1112e22584bf089d500e3df86bca8031c2c23e53ff8b3a17929fcc86d28621c0232ec43d087e19748b053e7848a0a929f2c27d05454f1e2f8861ca52717c494953c58bca17ac2ba83c091ff0634a1748e78b3e0d2c1dd93c4901b152c2a680228e2f0d0c13293cb280e14c69f2886c86ff15d4a0f408ba2de022ca13837f02da156c298859f20da20342f2453191ce45dc1bf87172292454c024816d0a56458c29894010b3645cca1a816d22a614c434985eb077a45842b5917522f20ce447f4531a2ee01242ad85310a5645c42b2856722ea4584a16859b22e610ec8b693f510da2294408941904be4f9a99fc24d0541239e1bf915302da156c295859d27f217a48b885650ace45d48b086a5077a0ee48b69163278e1c4a38bc37f02da156c2d085e50bd2454c99f91150e2e20368b08567282e45c238bc3bd28510dfea13837e8cbb15ac8ba452f80964fd21bfc37f28420dfc298852b22c6012c29785a10b3616748a4917322ee4ffc23980670faa1f4445288f9102220340a7865722a606343498c088a5f0dfc2ad9153031a239a1bfd1710ace45841a4852f0b3e0dfa297d1710ace45842b2917522c614bc2ce843b27fd14be02591710ace45842b29175087645b49ed87d7109621bc9fa91770d4a14bc29587d70faa212c452886f10220dcca01845108aa1c5c8a4408ba2de1974045541b8772179a32ed4270cba15c40b6942b0b3e506aa15c65d27f245dc0b6916300961654a0085a10b3645248b99153285650d68b693f510da229440893e70226097ca0c542ba2a61a4ca159178a86723ec45b853aa8632294476542b8672149c3d648ff8ef223faa00c57102da506a9fcc57102da1674473c6930bc9239608d81688cbb509c32e47bf8f7e218a433c8f911cd197632e859f22e205b4433916d20da4584016940122ee4fe48a4804922a650c4a1585e50ae645d4390869d08fe218c45288e50d7a08ac1505431a2ee165c089834104be50ac2f2853f0ae645d434e847f10c6229445d88110a76054c2f881cb0cce45ca9fcc65d10ce4fe2a00c16d22da454c06e911504fa4f9a836c59f077215d42f44867a8021976a13916300960d0c8b8816d22a619748a481130b32219c2cd859d22e645dc2f8806327ce41b48b693f501be21a487788fb066e22dc152853b049a1a748ba506da0da45c2a0cc15303a64272836c59b285650c48b0917304be45e42f8859902260d0c19c941910c62294467881102a641b40e5865707c208440d4861ca8630ef4a17d42b0bd5219e0b6865d22921664433916d27ce4f1e025825f01ba037c88a90ef04fa0cdc8bb82a527ea114c126886d22ea2294390869d11da1c02433d3e722e211cc32e91490b32044c025834304be219c8bb942d0a7e15d42b9916122ea1a74a178863114a22ec408853b02a617c49e3542f868650648b853c7a2e6072c346866890cf11cc2cc811300960d0c13e911520da50b42ba916107c20d5c42d88f90f62219c1b980af278e4272a16c5e528571a5c8bc465d80960d0c08d85a1267e05a488a827b22ee4f2c43488fb10ba1974a14c0dd22d919761a1847301b25014877408ba2de022c32e9421284f50548a95421a2a61a4c2cf8571284150962fa863ea83f0ee42f1541d84f605a29f8c341279b00b41ac465d811645bca0e91490cba50249f893fe8def17d4334465da2c64f342cc811300960d0c03387d30fae1f5447d884b114a22dc437881106e6501c0a781cb283e45dc37b853b0bde19748b994238d0a166c334541f8b32044c0a781cb0686507aa0ed16f0b4250748a98751267e4fdc8b6541da2de16840458571283a454aa10c18d0bc9507e2ce94030a9e1a6c29d865d22e61a14334541d830a506e2f294178d2245e238bc71704fe4452045d16f22e2022ca0b914900924f6c3e988fb10ba4c741dc9161068200b4a0cc35707c241b2a0bd40127f345b42cf93f922a550563a69178a8271fac3fb541183460b521bfc3b906fd4e069c0885ca81f00b423f54018b3e0d2c1dd837e811745c48b7916301165002a06d1732817102484e5407822616640a847b58b424cfa045c04b08e6019c3eb884b10de0d0c04591490f6a45dc9e59407222950263a59178a80f168499f9152a80b10f49fdc35922c11ed604591490f6a09ec8a947b58b42046c0c181688117012c239806701161ed2239c02d005211ca3dad1770b32044c1a187d30fae1f5447d884b114a22dc437881106e605440a786f7039614ec2f785f122e6166c337408b8b32044c0258739011644543da87d527f6229412f881102a11ed603380d9005a11ce877843d22c1022e2cc811300960d0c239915304fa034c045809521de00a403387d30faa23ec45287b5102200240a7807f21395006a00916d27fe4fdc8a9871d04fa06349f353fb8b3a166408983430fa61f5c3ea93fb11f6212c452868d116e21bc4089173280617c434d853aa8070d0c089859902a20dcc12f84510e2d50068b6915327ee)) (q (ReplayFast.packedGroup 6 0x16403148ef8b524f923dac0590f6905ae02e816a91db0d2499148c789e64b3a161c2c905860a0a45bc0230a96059a44fc42d08ed218e3d686cd0f5505462c681130116054242ec6730b8520fe38f93ee90271694989419b862a066a408c84b10251f561e883f288ab09cc16a43118b461c4213fd37f0b8d022e9bf85c880c7046c13f931080873fec021816d22a6018c025889f22c5018e0458ffb008605cc8a4915302da018ca0a911528523fec045804322a63b44769816d02e64524031805d0b5a05a41989415222a0d2c06c90ef048a0a9424f84ab0701018e0458ffb22c6010c0b991490236454c0b6806304f2016499c816280c73fec88a942901163fec02181732292445422a90ef22c60e641a1915302da018c19b831104f61cf4151465d823609ec2d5816482d3046c0b4816704e6077a22ac0d91ff50dee08d93fa80873fec0458043074a45841d6916d087a454c7fd808b00860eb48b6839922c60e141bd847122f21d3c9f6437b907e3fea1abc05d2625010e7fd88112292012404588112292163422a804306ae45b47fd885d0cba43bc43191610faa0dea431c08b26ca1f5646288a50faa4f6a42ec08b0e4645dc23a93f6902311548a9835722da3fec0c0942a86b30d042b0835888ab010c228835722da3fec04591630686162c025837310d221b447d88a510ba2314a10917501be43bc0458443279a45821bdc08b28321722021c35722da3fec045915306f6115402191770b122044431805b0bde4cb48a4825f022601240a888131096231ca0e48639022022c02191770b120dec1ab916d1ff6458c02593f510da229446293652842505c8b048119ff60d5c9f5916c8bdf0604a0a404388aa0dec8a98ffb04fa1974877932d0086016c02c9163229217bc9ed465d86ae45b406f8ffa88ab115488a4605a58e0c7a22ac35722da03747fd437ba2a60d5c8b68ffb01161c74391872522ee45d435280dd222a09f41bd92dd0b5245cca05916288830d0c22a4439888210e22f7c1130116162c3eb87d510962294463881127b2172c0a791710ce2072ca1643579ff6022c9e7835708a211bc2389177222a011c8a986050cba50342f7465d84be09948a48181089d18160458ffb06ae4f3c237917708e24be488a45ef8b1223ba1abd3cf1ff6454c1ab8049113e06048a44357a2a64f3c7fd808b10c644541ab86050bde45dc2c493a500b6022c996825f04f2452408981511026212c463865d0b9118161ab8ffb011617bc8bb871f22ea10fc9d245ef86ae4f3c431911500b6454c7fd827d265a4e921abd3cf10c6445402d91531ff6022c3e987d70faa502447d884b114a452445b885d118e2044089858d02a2097c99690ef00524f848bb940501161b9c38f917922ea50d404583410ac20d5c29d85c707ae17bc338860522e215e447653e1811616a49f2837b076e45d48b0855f257b0d041ac486381164af48a4858d10c645dc9e888131096231c9f094058b92157ca1b53e190c645dc7fd808b25f31c7c8ba80d9087e43ba431d2bd22923fec8a993cf01b243bc39e808b27c20edc8b083410ac200b439e808b280a218c452881100a6097c38a52bd9ff6454c9e7834b023601742d6818107024be41db80d904f645848779177005a4af2a04c7d311f621749e7834b1ff6022c02e85ad07020edc8b08341279b15849e653fd822605429e7cffb0116458c1a1858b00964ff49e753a5a74a43ba9e7d163285e50c48b193cf22ee022c3eb884b118e50249dd9437a2ea1584a1ac43b22c150c69e79177011616bc38e871f22f245d429384af08760f0a9e7d1530e7a4f3c13e8714a79f454c88a873d279d50be7fd804b27b550b632b91730b461bda9fec45127fa0dcaa06c84b0fae4f6a99cc1e5281923be46388ef267150aea0a93f6a843157c39293baa83b4d942e491612833157ca0bc44322e9505608d941488ab11541b9489f8092505c08d9148912b117c25d889511ea227aa0bc049008e452488a941584f24be2a04c55f0e3e4eea9fdc5ab28394f3e7fd808b0b5e036487793e1087a0f0a9d2c02900cd4c6e46288a50faa019a981c05d26054af60458589076e45841a08385087e505c8ba88630e3e229446293cea2df0d04016931a91db1de431d43bb8fae4e942e3437fa74a1f5a045c37f01160e148b7859f06964af47fd915322de0eec47648e780b6239a95ed2bd22294f961a5805b08ea0e029e2c4ef08914d0e27d9342a13b1a342f348cb91f6232a1bfd16301160dfc476940922dd23fe2b586bc91db23b48a947df91f21f7a476d16f01160e1447f483fa1de036488a437fa2da0e5c7fd4153921a20fc15a408ba2de022c0a9805b222a3fec8a9837f07771d44a14437fa2a63fec02d911528520eec47f41e98b3e0dfa0a9d16f22a650548b7808b22c607a48a485991ff6454c0219421213a06340a9916d278a037c43690ef114a0cdc47682a505464f94126825f22ee45d4229869d0e421c02239c5470bc9054e8b78ffb08e6022c8a981e92292458c2cc9421031a4274089834300863b4c7688337054a0a8c110825f04ee4fec12282d52856054ca0c880ea85745bc0e581d322e6166c34685fd0cd14fee2cc8113068650ac0a9880f11f6217420491730b361a342f2855b0aea4feaa15c1cb03a645cc2cd868d0bca08442b9942785e2) (q (ReplayFast.packedGroup 6 0x416c93b816928a6011ca2d855f24f6156ca3043598fa64beca29905b2112009c195835924dd51860c3824b0279517e82d804728a6422493b832b24de05a42b1945b24b151760138066a8b7009c2c3867707770eec0335453865649bca27d05b07564962a24c0dd24c551160e983f6a83305fca0c543b831615dca14c24902790cae195818d23e949f602d931ca0db15bc9b845938b26009ca24432ba4ee4964a2e91f502d20cac93e943120d949f692c908920b648941f8839f28510cae195918b24b20e1482d9089004e513c0b4927700ce1f4c97d927d28be489293ec56f25b10cae93b943b24b25114912832b28a615dc82d9089004e513c0b483dd00ce1f4c10492fb0bca4dc42b5927d0e7e49eaa22d4530aee49dca22925928b6517e1dc945d87fa4902a2dc2090bcd511693b943b8b3e50ea195c385288a0cac9315459879e17faa2bc59f0bcd51561108284a8a715dc09d803f244a04e482d9089004e513c0b491f5287a092c93d856b257a514643287d700cd513e82d944d808a43829e4c59f07724f22a25c593009251260e9806728874e0c0a7432ba69249f20b4d2770656510c937800b02da416c0b491bf02de462c01d910d27ce50eaa23c0df24c54f9e82d80d901be450c473926282d3168482d8fb71f6a511c8a180d901ba47d4886926302d20cdc3a893e6a88f1ed48fa5443a0b605d48c5803b221a50ec82d91f502e646fc0b6941501b2450a195c32b24ed50f682d944524c61d44a21943d2481511682d83a924b1510e82d906d244a51061cf9258a87f416ca1ec39324b10cae82d816d1f6e3ed4a1e926f0656462c0b791bf23ea16843da90e12286036406e910d24c60cdc3a882a5048a05a402e840924810cae0b68577027a04ec17891f5037650fc8a1905b1f6e3ed4124823d221a0b5406f832b04ee498c3a882a2a87f416c06c91f504924432a1ed05b02da3edc7da817302ea46fc8fa918b28720174a1dd24108124382a1cd43702d214f409e813b047a06ec0ef82d504ea058aa1bc1c1048604daa1ac3b906d550c63a6927ca85f16b40b3542d827a04ec121942b83760b523ecc7b10fb201e2a14c3dd17bd508611083150509507e2bb813a920324041b9533d8b364cf2a0ec56f26d24bb495e54198b4215dca0bc8e502ce04f40cd813aa81b160c09e540b8b0604eaa04c12b23150fde2c68173029d0fc61f884c107ed4aee95d9174a80f0c5c142444180aa1102a02c0f902194fee34e847f0e02227443053f7914e145a9f7c517111222a29f6c22104a54fae2218254a7cb089c76953db892a4f6a9f0c6d508894f6e2448df8a7b3144408653cf8b3615c434285e4a79b0f6c9b353cb8d1a4de2971d2e30e354ede276877aa74b1d0c152539d8fd64a2a9cdc55d0cf2170a9cbc24d0889221e44687e88b97221c2e5538f814a026a8bac03322e94d8e9b18b630166351a9b1c0b9016a2d1a9adc0b906e54d5615b828aa6a715d41b553498e964c4299ec68b0bc54ce62ce8731283d4cb69f48372a647111c442c4cf07dd1736442885e8b97173429585caa6231a5c2f552f987a201b2974cecd1d9e1362969c31525a54b661ee9370a59f1d1422652bba5d64ac295cd2b10ac200dc46092fb2579221e44388c4a56315842e351798b4a0e02298c53121dd45de293874b095d45d61ee93668d4b1d74352875aa2e715ec1b551718bb61ce43a286ab0ab145b60fe85e6a2c74a84450516187fe454e1fe90a4921b131c224490190de20440a748f983ca169c0b348f58e6a1aaa475c5ad070123a62d5939c82d306040b448d98ec24d22468c2e9257523261ca94208e2f015c38b48bd86864f2a04bc097272d22ee347938e9173044499e48b18ec24d4a457c76726c522962809354914713bc96c47778ec21dda096c1110259049e088812682570444095435386820d4a1aac34106a90d6e1a0835a829b044c0a6437386860dca0a7c113029d1e263b187888f1f1d8c3c7478b8ec61e2a3c3c7630f0d22863b092b890b31d8497447738ec21dca3bac7610ee91e363b1878c8fff21643ff47f390b21fca445c8b1111521ee45888ae909722c443d47c190961f023ebc84b0fad211645288448f7b22943de486d914a21b23eec8a50fb917ce46c85f290f3236443c487391b221ca40cc8d9103120ce47a8832902f23d440b4889920222223ddc9010f7521de4808876911b24344464837921a20da421c8d11085087e468821e913b2344475488591d22212423c8f9108d1ec647c87b08be723242f9453b917a14ea44dc8bb0a75223e45c853a8977228c25d488d913612ea445c8a10975222644e84ba8857223c2154847911210aa422c88d0855210e445842a856b211c15a484190860ad2416c84505691eee42082b4843f20b410f40098f7600223dcc7b900111ec63d880088f7b1ef400447c18f8200228a4c54f0c7944562d2825ca1df015ca03452f872e14ba7fdc119276d3b4e3b4939a825315a409447818ece1e02768c50726b5026e075809a8d571da435541a7823a069a0b3c11b02cd059608d816487ab0d341ea413f823204fa09ec119027904e608c81388277046409d41638236058a2ffc76b0bfd1dfe3b3877e8efb1d9c3be477b8ece1dea1c0c34b070104de08c8136820703a408147838ece1e0a47dc2eb25610dae1a4836a80c7) (ReplayFast.packedGroup 6 0x4eb618393aca9af4bd428c54d58ba20dd41df54d3899e132423d54d181fe06e63fa8516836b06e415481b486270c4c3d654cfa42241041c6922aa99b0e7c1ce9056a447486481983ab2445460e145828502aa0a928a6c2db29394006800918302e6453209fc581027d525e20b9496a9971f3425d54c9810e198c0ed54c7864253163f8878aa987208c0ea54c18b560592a5fc2ef25f952f62de9274a977064c0a181d6a973064c04381daa96f1954a5ac30d0a121e32a59c123047552c62be813aa95f139c30894a30ee949de0ed9277081d517e04e945ea95b138c3ba54ab8ec61bb410a93a30f1552a641481daa94f15f409c48298ffa20a211bc12303660acc11b54a58caa1e22a51c19311fa2414411881f11ae075ca50c1b302e219f2a4fc1390b0215f43c153ad89f64eb2a4ec193036d22c627188b087cb0f341f2549b8f265266367877ea92f0c04329850525c905760ae93b2a92b1ef444d54938602519e2809466a9230c043c554698a0a51a2a47c89708c5523632a88d8a89f0bd4a27548b8a0e0c34a3454898caa1e32a43c22104ad51d63669474a90b13241f95483a58a1dca0acc1590501520628493dca8ff0c84a3ed2b50ee951ee32992e4a8f31124a3bc4cf07e551d617a879309da1dfa425c84b07c54e7e9cf878aa8e70f341f1467b921619ea481c2e512061dcaa38c83b0ff1513e276944ea8df105c943546da52a1e32a35c7cd11ed513e3cb944ea8d3194c3c654678dd61e2aa32c507010e0402a31c42d08f1517e356825684d3050c134545d879a103aa2dc09d04b1514e32a92e4a89f18bc97e52e5a5ca1e32a26d317081d4b8e2d192e2a893184445093bda77a06caa04c7630dfa0854a0454478b520972440c88108155106331878ca87f028c0794903920608e2a1ec42d088950ee25c83e4a86f14149ee54318e5250b63e38910a837222c48a5409a7461e3a9f3c6fd0f154f7618393ad8dda1e2a98fd2e10b36179a93dc5a102c949de4158882a4df21e43f74897912e2452931c6e10f15212e4258906a483160409c522587aa13628fac90510f20f928dfc35107c5462e2249143888a443601e9172a1c300ec09b508981561b84142505b80ee2c527dbc577027120b609c81370a7a002c0b3437f810e2ed2198c05b06f90cae2ba941a854316640a7418b8b1a01241fb93fd042a0c0c0b4c1db104e20b2023d05b02d246fc0c5804702de0dfc01d918a808f47d47db905b21c201141959225005a019c14488c50fa222d40b491bf008e4ff412f82a124de15842e4871d06620cdc14f4331a3ea3edc82d90e1008a0cac912802d00ce1f4c990818b04560924a0442a182d246fc82d90e1008a3edc1959225005a019c3e888b5008e4ff412f91f50fa64c8497d818b24b20cc40c6918b054215bc115812a808f47d47db905b21c201141959225005a019c3e9932125f6062c0b491bf0a5616349379259231604ac1158047066206341504331a0b600b43a3847f24f5011e295905b065648940168fb721c2011403387d3264247d40c58169237e1634937925923164da40d485850fa222d4023825f029a072c346818d04220cc414985e49f6f0cac912944120b50cae195908886ff062c0b491bf20b605bc0b9918b23ea50ec937432b831605a48df90e120b60cac93781730b1a110c93d855f1f6e498c1d687250b260dfc2e44fb7887a062a41ec54927b90cae870832b03160ee421e926320b64c7402d80dd2285062e0c591f4805300a41d192bc880f2134192418ba21a416c0c5944683a34c7c095418ba0b60364870818b24de416c014804502d246fc0b9944f00ce1f4445a83f70226163424193fd03a2101c92080470b4a450c02d8471260d101e014804500ce1f449b687d306860dcc203807f0f6e0234048808f04d620f4231418ba0b64f9c9208169237e062c8c5816f00524384022818d287e019ca1e80470d1a1f4c97d90e10656416c0148fb70ab615d493b4fb7808e166c9bc85e70e8e0ee493d847f2449062e023857703161a347db5277a57a489292cc03b28753edea1893788bfb00ec2c0825102790d66427832286af162c1cc802b034f158c1dd4169808e169c82d8fb71f6a07940b4816d02ce0594009800b06ae1a34937817523ea462c13a8273286e0b540dd85fd034d0d5e02381e50b4e4eb402381e50b4e05b40b3800b02ca416c7db8fb506ae49bc0ba91f5231609d4139942c86af05b40239379286247d20b4c04703ca169c82d816924de4fcc0c1868d00b2450c198937923ea1d44a244331808e1a349d64169808e169c870905b02d20cc41c2839906ae4902198d05b0b2642220b4c04703ca169c8708169231605f40b3805d065749041ff925882d347d43e9932120b600ac45c81a90ac60a24462804703ca169c7db8fb50302059c0b2805d04ea09cc92083990b16171c3388669042217f419882d4808f49dc0b4832b24de514c023918b289a158c2c383590b8d5136a29908902d2416c46282890b264382a1cc28928b9164e013804500cd0d6633b9258808f416c93b8169008e46fc02494532112164c8704047a89a011c8a18fb71f6a01640be8359244a00fca1c91f4a89b416ca26945320b64224013816900cd011ea29905b2112009c0b4804700ce47d4a2f918b065649bc3e992fb211249648ba9225007e)))) (q (q (ReplayFast.packedGroup 6 0x2ec020816d01d603a42398e29024215f475b81c3007653cc0058025027208ac01480d729f638f471c8e1d1c9215841d092bd0e4a218447180db11fe387c34e827d1c99035e06b837b01be3a7a1bdc17301be3a5206bcf9702e63bf2014c0bb1c5215f40b681c3027208ac23994f300823adc01f803b0016035c1bd8e931d2e3ad47588e911d663afc75e87230ac200a434e94029d2f037406c8e9c9d2738e470e80db1c3d38a60b68ec31c52386474988f91c8a100c71a4e939d8638a402e8e7b9c6238641ff8e348def1a2437b4e2982da01042398ec301ae3c0471480dd1f2d035e07584cd09a603a402c806304f2505423b80d69c5301040ba8ed51d8611cc73d950906923b5408d80eb01da00f401180591c5139ee0ba8ed51d86037c7498ed501d24e5c9e18e2981ba3aaa239c4731dae38a2239c04102da3adc01d8e291d2e037c790404182da135c15e84c50596010473d857d1d6e070c01d803f02720fbc12b84731dd63bba239c6931e9a1d142394eef9f4638a2775ce7b02da3adc005804111f23cb478e84031ce13b7e71a8e19080639120bfc1c30afa1a4c0bf86409cf70104714816d0082200c76b85710d2616842f2874b1e71200e7778e2880834c9c0b6804100163adc73d85710ea217942d08803087e394273dc16d0082002c75b8ec300ba1bdc4018e7a9d9b3c240b78ede8bdf010c0b78ef8887f3bac0b78f10808305b407582bd098a03b4782804103864caca79936b264e1904401877e80833c140b682bd098a17bc34987510bd617941de8547101a4dac31d8041100610fc3bf45ef82da3b0c47c85ef10063b0c0b6942f1cf517be4018ec302da23e47cd85ef1cf539fe73b8e349cf7394473d8ecd081239fa7cdc1fd03e23c1426b84c51f363b6c1f7863e9f3707f40f882bd098a4dac320877f087e0102782c16d0a7a14fc2bd85710afa4dac761816703fa200c0f88f049d873b0c7cd8e3c9f5f1efc47f4e7f9cfe05d473646f78b4e079437b4f019d6a05d47554ecd9ed205d47664eef9dde05bc7634ed79e4a05d47634ec39d863c040b78ed69d8705cc0ba8ec29f473c940b98eee9f3738940b88e209f0b1a4c2d0951293ff03ac07689fb13fe008a7b6c73b27fd3d3634985710c7d3ca6349857128ad3c1615e84c50c8218fc2bc877e9db703ac07685510aa6008a75bc1c3296102ee05d8f849d071604a304e63a55e4da205dc0bb1cc5390607580ed02360174011480381d25402299c80326d102ee05d8e82819b05bc03340bb9c823ca405d853301991f7e02c827902c514ce0c081e5285e0ffc7b640bb9e0a14cc05d40cd88063eba05dc4031f5e03342c993830175033626b84c507e60e141c983ab073e0ea47b68fa31e9a3e6c2ba9435001645e4346849f03d102ee03480451e0a100c7d780cd1d6e009c2c987d30fa20a2497d80bb118a0ffc7b68edb27fa014c2cb8fa3008e1f7c7944edb8396009c26b84c507e6097c0a582651e52011c3ef8fa322ea3d347dc8edb2a4e158c33885c90e3a4f7a7dcc4c509a6061c476803f0b060edc7dad461027a092422447df8b4a1a340c6873b065617947a6855b25b103367828027008a1f7c7dc85930fa61f4497d83ff1eda3ed445a93fd04be03327dac52b0b1a165c7d18fb511de0ee496c8f4c9f730e4c1d583a91eda3e8c4738f9a819b03ac07483ff1eda016c06647df9e0a14ce0b6952302de3ca476d857708063ebc34693790e9a3ee205dc1130fbe22d40a7814d011214cc05d87b0aa4f05bc1d5858d034d549628480feaa473c140b98fa28b9b17349b855218aba05cc2e3551f8b864bac8ba551d82e2010a75dcebb01ba3e72a8dc4e705d61dd2a8cd29f064539de73b840307fe3dc2993c6951d1a1a2434a9326a85f0174a175327a64e3e422f7c4cd09a601742d685ef260e4c4c1db837b08f54c9e2018fc49cf73b7c0ba8fa69cef135c26684c509a639ec99383fd1ced52062849481252e4d72a7cc0170032166ca7c551781b63872a8ac5a50ded54362fa85a7058a0b2c2b8950d279e4e143828284aa2715c42f354238bea508aa88cf511e5a11fca798fbcaa1f1ed475d550d82360614a7cc5710596134c2fa93cf0ab21d1c39d86aaa6174c2c31e4805900a01e20bfc2bd059616840bf85e51f6e53e447286cf00760a4412b413f807604faa85c7351ca10d5e02583568d0f1a1c2d193148c8b00f4322427d84fa0332a84c0df1d25541e0258372878b0d241a583c4a72f03ac26284d3272e02a2a82c5890e461722a81c0eb01d211c406755018a4e0cec086480d81d603b44065375a6ea4dc2a7fc3e1074a4dc2a7ed4fd1ebe0ea47b254fd87260e5c7be5451a8a24dc2771ceeb0e7e3b8aa7dce2d007e38829e1c2792785534627e94d0a9f303ac07694f88bbf177c1e154f9827604642a18022a9ef0bfc19140fb816a03eaa7ac78f04c2075a457c4f105e622baa79c24b027153c603b80f4a9df0d3c1a584788db3105426e807701ea49bc36c54ed89be51faa75c50f0e16032423d54e98ed617ec26c54e789c250faa72c0c1018e008aa6ac62d09e610b424e835d29aa11149429356a9c713ec3b184e111115386216849d088d04fe128813ea9bf0d241a683ec8db313741f246c78d8e1b642ac54dd89f64eb49a08516a9b713dc27d8d98a9b30f241e0859f260d) (ReplayFast.packedGroup 6 0x11127a8c19f28b13c662558f189e9b0bec9624f4791f60274356844a9e7b0bfc07f4f39862e0b5279ac31903d53cc605e8f2d8a0603f2790c4cf07d93c7630794ac9e330d742254f158ab21c240af82829e230b240e447098e0a1c242ac4f098442501a782c30b28a53c0617594489dfb1d8c9a1426f871609ba031c69500c53be62c695209deb0b7ca7646d985ce1b62777c39d25753bae185948890bb161c42e4e198abe3862380c56d0e0103ee28180fa9dcf0b8ca1f435782ea0d5a771c0492889211e01c941c908b0d1c4224843868e211a3b2c347108510ae1a3842a8be71d942f9421f822e087a76fc2e71d553a5e2848e969d230c1c7484e3985e638e271ac2eb1c6923fe2c088fe9daf00e48364ed583063e12150c05705413b362c094f28657167c1954ecb8746503a75fc03708fd22f602a88bc9c830d2c7204ebd807e502a475c05d11d53aee01f8ffa9d630c3494e92951d613ad6a458eb3a6824a32758c5091d2e03f437080ab08f53ab626e84230a313aae27294f09d3f13ec20e947a9d3b138417184950a2e4bd4a734e97861a1e2a74ac2eb09ce1fac95080f328be23ea749c15527653a4628093e69d1b140418086eb298a0c9a73fc4eb0a5139ee27d85169cdb1b542244e5189ee393627085169c934a543c4826102a5391628180b501f938f628b93410f1538e6367877c9c6b139c07a4e318c721e02716c459111138a638c8f949c4b0bec18f43eb87d20fac26c426f8b1600b42b0916f2776123c99692bc84db09bc156826c87ef01241fb485d8aba217270fc6892a2917d62fa8e1d8b4a199270cc5890e3e1722380c2330255163e05d858f0d2a39422c7ce350b1e38c41ff8e188b1f1c042c785a51c8a0b142d48e4d0b5a389416782cb00b638640f58e1f0516074c1328e1c8b1f1c042d28e450b5239342d68e250b0a163c71e8025101a38a4a818e390e4638640e9804f029e22d445f936529f6158c71a86770b8938a638085a5058a16a472685ad0596387c1458e191c4a099472282cf058a074c0f58e1d9952194c65249ff8c921bfa47fc18729e51c063808ede91cb0d741e4427f84fe053a045c08b029d1c0698a80ba8bdf1b343bf458f9cf6167c05d86931c6a386420193151c8910fe21f8f651ebe0e6c79e443f887e3d1c1c78f40887f0e241c38f7c84fb15bc01c827c86f700649c8427da6e24bb49b4417fa64a22e20b2c8b526da4d6c87740d7a60a1dd2014c29101a1009605d80250051018e3bc805186721e9a012c0d702fe167c028806302ca00942f7827d02de0ff477a427d89ae133426284d307fa4ba20bfc05100c6059440186930ae205b42f2874d087d059616280d7004a191c03186930ae205b41678eb7038600ec239813902ca09f40bf85e5052e07ac108417f8d2615c40bf41658ae2070c239869302ca05fe2a3936b0c7d05962b881c3027211cc34985e50d9e4dac32040d780c61a4c2b8816d0b3a3db42f288030e623adc01d827c804b1a4c01285f50083166c332402580c601442b8804102da3b347ce8fc11d6e070c2398f2d004a04e47a894f304560e8c7de95110d3a1c847d7406380c605b406b80411f3a014406e950f1e59035e2d088f903ca006402c950d02c9018e0b680631d6e11cc005936b02fd018e2b8816d0d26014406b80631eda01041bd40d781ae15c40b686930b4217947c284d7099a131426987011cda163c20492e88b1f3b9c2c7871d070a16841a5805d07724c1c7208ecb08a200949fd8ee28e03133406b857102da1a4c2d085e50e3a3e141c280510082134c074802b0e020d2c02e83b9260e3904228847b27863cd478a858f27f63cc439f8f388e03010407584cd09a603a423b870100b2033a380c57102da1a4c2d085e50082014426684c501d20dec3a683370a5204321bdc37b1d59035e0b6825f0b4205940f288e500b20144349857100823aec2d0816d04be113c06b85e486f7037479040d781ae1024738874d1d19035e78c874d1ef10146349857102da035c2d085e51c3a15c40b6869301ae16842f2871d1f0a0e140208e39099a134c1bd8e1f00b2018c9f988e51c9a391412f858f00a2114423b834b07723904716802527f6392439f8e5080a338642d093071c62114c9f98e450b1e1c74718805127ea21ac44e8e510e021cfc34e8e4886f705b406b85a11c320dec22781651c6207942048e4486f705b405585710d26035c2d085e5058a0b2ca85828481af010471c837b1c3e545c1bd8e1f1c4a010471c86930ae205b426682c50596134c71088031eda11ec1458e4d0b2e099422b8d5f01ae27fca7c8e450ca6359206bc16d0d2615c47b68e4d0082009401e8e2d01ae39fc6b0933f27250dee712816d06f623fc4018e2180763ada47fc0410d2615c40b680eb099a134c0748f6d24b2393471085971c52097c47f8e2d272e035c01c800b019e114423b859f0bca39fe38e874727f6392247fc25f02da15c47b68e4d0b2e49647108e3901d600f447f80a91c924e4c115856d0d3a1af446e886705221c040f484531c6138a626684d301d24c3c068805b08ed0dee020816d098a134c1bd8473100623fc2244e1d8e9a394247fc16d0e8e4f249e78e7e88e700fc75b437b80821314269844684fb05b415e82cb1006095c0e18fb681af010471c816d070a0e247948e308053)) (q (ReplayFast.packedGroup 6 0x1deaaedc123180d09a60a18f8504d157669478e90a85b50b439554098326502205ec0bd2b3d575e27395c0abab05c4820555b860e556aae9c50f27a55746600812318e9038618385090166038407e55cf85de17baae6c2d90471572e16f8774ab930f6c6d846a98b521aa2ae3c19305c21eea3bbc2e50eed3a4e14a8e92aa670c34a999466a80f0c540aa830d0a123a4ca038282ab8b4a843b895c3a5e61eec11781b2aae345e46f08c790c26381a8bcd5710c1e45e2ab8d57118e938c617a8e30ab833ef477355bf85ea0b5241ac57d0c7520be171882f106a054c3e584b71dcd08b605182e32a6208d425b822caa630b8c05195311dcd56f618095b0aaeb0c34aba55618602558221ac4350d554e86183955b0dfa02e49d055bb8ed208a416a55b98a9a154c33255b78bc212ac47255b585b2052aaadc5012ab556ce30086ad0eed551695b88fb013a5512ad8c6051dcd17be27885eeab430acc10995a0aa2f56c4a8b8ce4ab63198c3298cde846323f43f482e3256e08c447d41dd83ba2132ad7c62d0ef54b2637e92c8ab5b0bec1808d6cab570fac22246b789e61adaad4c64703d5569e30094be8d970bbc3bf46b78c661b2c3bd46b18d621adc29d55a58b3e1562a8bc6571c113aae366877a90830c5ca8b4833a93a4f24755422d906621020d8c22d0361568e0aa92d2aa8b1ab4a9547edaa8a1fb2a04c3030caa1404a0455a1850605040eb5591ab225632acfc3070dfa4e84748530b8af24c2aacec5770279566e11395998d823b4a0eed29d2a4907660ee82af03b1565e32a866b23f9565633a8774ab2718041f85565aaca133c9af55918fe62424965558f8d5a1d5aac6c4e71dcd562e21686e108f53cc61828f30ab130c1ca3455878fd603caa06c03f281954c63f688330469073e0e78152a9e3241c3e58ee68da31b442ac4df389920fba35fc6bf29e235b235fc6bf1c161bc46fb46bf8dda1bf46f946bbaa622132296c6bf0a5a1aeaac2c30128d1560e16d81b2ab034a54a48478b8fd24a543c5557f85e654dc3c1557d84ae00ec12a557b8a120c3407e557985e61b6c2788782aa4b0c34a92530986d2029c984557789de0fd4267844caaeb0c8c94f847caae7131c08155718c323772ab7c375078d06860d092f8a8b71ab4a2d556d85f64a0c376956b8a0a5312ab4c2df25212dee05c80b316f5559e24e842d2acb0d74984415d818a0572ab1c5790c795586947878caabf235c33e5471a8e2099a94cd4b5061a142494c554384a6550c09d555d8afa18f2aadc6fd0f1d50463b59410aab310b424e955789de0d7422255558ae21794aa9c5470c79554606280bf0045553e277952aa65313bc994554d8d5e1ecaaa5c89708bd552616d8324aa8f1fe4aa2c7e701c5517e18b945e94f729ec53f8022a1131424186929d252a4222aa1c2530b02095aaa0c3170505056618b81589e73088479c553f8326543aa9ec25505aa54ee0908191036554e6271860f0eed54de12a857d257503863fc87e701c154d6279862d0f0554ce48a87fd1c8954c694a8e96aa5f4f240db551daa3a1dd2724c30b104639220a5c301064905260a5814929294ffe9ff81b0a81f0c2ca07552d832606c2a95c49f254d4ffe04e93feaa53143c08155278bba1d72a91d2b511f55486185865503b50fb627783ecaa3b12c43c655178a1e032408155158b521c4aa88c0ab0282515aa87c65720d954363e58914aa174f240d8550986120c2c5c5550389a2130c223481f8fde207c0da542b860650aaa80c54b0aa21992a7dc5a70ccd53e62d085e4a80f1b8405594069f833f043fc54f385d64ada96cc4330e061b0c96c5403861a1424a0194b4a9e335a43758d5ca9db0e2c81a545784420a02a29c2eb28a54fee17584e727f5404ea2b9012a9c3233430e54c38ffa245474b54ad8a060c3474880bd280552a618594668483090416a54a5906e1fa2a44c33d234151ee3078d8684db20ec13654798426027412d4159818a0562a30c5011dd5517e38580c9050911f6284935c82d7138c1ef877482c753040b5816300b211f2a2bd00502e2415aa0ec2210266066c3b4941ca8a74adc47d8ffb813a3feaa24c0b90dfa09b2a22c4ef28f14e269c486bca8830b7c3b9543f909a0c9a3c5c5050f1538e631787911c7150d630280eea8571bb4a52541d8442066c18a876b1e2950561788f1104a51e063168780a81f1414a20540b8bc21d72a03ce9728074a5c07e50899d2e422407e53ff824209629fdc77525be38d225ec4bd29091b4e3b5819f05a904ce17881330da60952724ce4903ad4fce308819303654f9e30292b6a7bf139c17580f325be23ea8a6d14d2793207c3f753c386ba53820b3c05902cd4ece17e93590326530c42652f7a5ee18729cbc50726b94e4e17f9391aa3239129c1c35d07e14d6e12c8ebd08954d0e94f80fea67f0bf417f8b28a65b1784a0f5327909a4c1694e8ed0a5db0b2415d8254a5d3357405a8b4aa5b3089435552bb84aa095c957c03b0275496646b8852933326644cd855895732ad455c8558a2f31844630516f89de0d74790cf21088941b6768830929513fee356825a9f831f9c0724fb985fa3ee27ded2c7064d3ee617d8ca29f5f54649ae4fa3aa3a46aa7cec2f1047a50aa7cdd2af02553e1615981d69edb237435e4f658d7a238c4474f5f885e) (q (ReplayFast.packedGroup 6 0x175e1808501298a582a1f6d43d0bb2175c07083ed1af91dbe39c8cc487db1ce42ba83ed0e621cec2bb87350ae217642eb8eab174247a48e482df04b2027462d876f1c4a4b1ca79476f8ede352c3858db88edf1dbc2468dcc8edf1b84ae843ed8e7215d42eb85d907da343c39a873b19890fb639a87390e621cec2ec85770bae15c42ba85db01c23aac5d0943d17ca35f48ff84c123d20b9437091c923ee1dbc1f6915f024a11fc43088992b923734ae8c3010a02531aae4c6e10e3a373424c84fb2bee5242a1ec7350e721cec2ba8cc5a3d2472462dc3a3204d2e96ae88d249743176c2ba85d70bb21cec39887391b96302c032901b0926123470396831bf503862ba85710bae176439d87310e721cd45d08ba501c110962748444883f13f428c93411d2d03863be820501c2372c62d81f9198a0fc417388331b6503863be841f01c2042c1f891d5084a10846f040e18efa042c0828065092612346fa8b890e16112c6b58e0d013a038220fc77d0216381c249877d0216381c7908de7083e019481f4ba5a87a2e942ba85710bae176439d87310e721cd4102877d1e4257240859570ab93112c04e84c123d259fc8e4968707db0fb41cd95c8ad0f137c28c88a92d0b1faca79567f89f6124c6e644c1899e1304222567d89d211149f1c4c70a5145e680f915902de46625d2c5710e761cd48fb87350e7245e439885d90ae215d45d28611040a4f8cb3f8c55091259f4629568189de1112b3fc493091a59f46355179974a175c2ec943d021618443079179040a124c6285179840a45e2a1ec5710e762fee39a91f6974b1cec39c873523d12e862ed85750ae2175c2ec873b0e721cd4b3f8ba527c61cd439c87310e7617642eb85710aea176cb3f8ba517f647a48fb86112d0208145ce848509de50f45d05681840a2e8a5fdc7350e721cc439d85d90bae15c42ba85db2cfe2e945f28c0123d21214b3e8bfa974b042cb428be51802124cb42968124ca18641028ba4ad0b5a0430791f6ad032f7c5f7849317e249943088205173d59fe39885710e6a176c2eb85d90e761ce4b3f810b2d015a0e274943cad031df45f48c0509261df45fa8be9181610848ea567f8e6215c42ba87391e4313bc79053e389d64f8c294567d89de50f23bec2ef0ef959ee0598305037159e63cd877ea54f13a424d92a6acef139c28992f111f5564e45492a12b26546aa09d4f3282603f2b3acee7282639120eec1dd064d587627d82df2c3959ce16f934f1cf551f616f861128fa5522b12c6cf2c4959c6946966f8cfe59b646b88acacd718b4b305669892a146aaf7d5ef0645599e17787990f0157beaf78854ab9f1e54ae756658246010ab31c59f04b959863c88eaaacbf1894a2c565d8c661b5c3c1565b861a519ab2cc2d906455136043944ca7471d8c0c993a31dd5595e27b84870a2d543e043950eacab0b8c07956538dd61192b09c30b1c7909be025826e80c71d0c03154e785ba584a380c0350e0110d617194e6845308a421a418b82e6062aa55c307295508de1708236a2e317548b840d789be035ab28c307193558f616e963cab7703acadd564f85f63bd2b26c70b08ed51b627d946d0a2d592e5ee8bc9295a2bcab24c30105fa0bec6545647a05a0e74824564585d21dcab21c2e701e9584e1739612968b2d147488b60ac834d64598563f8b521c6a45bc11b116d30ce76f8c32ac7b181407a563b89f613f427b8b82ac7310ec12b5637a5be22c2b1ac2ff1c8923ce17f88f2ac6722a428c438180b60e023fac7f50a3158c62d68558ac5f124c62e562d892a124c6e851a982ea05bc8d441a5834a17fab15c77525420c041ac5629899e1304224562785ce03cab12c2f30f0557deafb8914ac4713ec73d830128db51b4453562189f65242b0fc4fb2c3b0c049a8561ba69a0c9ab0cc4ab078d585e1e1834906be1562b0ac3011df9584e1758c4caa87003411180a52a854e3e218938e8d9308943645611874a483a79cc0e91e71583e3179578ac1b0b7407a560b85be052ab04c57d0c8515ce2b9857704a94e7e37686fd1b2909c69cf8270ac0f4a7caa4560586024d82363c2f30d8e1e0a71ec4fb1c79580e18481b8a71f088c9c746c98d923b4ab00c4950912124c6dd42519d7a111c1288444abff0bc412b53439b163b7c62551b18fd63b7a8cbd229248a0e6481f517b87c231423fac7f501f906e627e81b901f9452e17f9342a017402c8a5817102ea401a8a5cff702e6451a805d157232e05bc80e4ffda2f63ff40b8817520153ff67fe8173229545ee8bd904902de46c2afec4df09ba2ddaafdc2db05be268aafcc4df09ba3632afbc87b0a3157d695a8326a9070b7ca4155f38a321fd407f55f186125342af7c87b0a3557b624484951b291b4636086d0abd73b7c9639548abd30c04ad3d28f28cd2076a4e881d1dd53aae2788eaa903f01dc309881f1dbd20ce03b86131065557e1848e44a8e3557c4894f8588fa1fec413865502863e14a3854af8caa0b9ca5754a79d7a529c1f853c9898a569c01252b7a7e64f2495b5471861a02cca3855e79dd64b5c78e5471a8e211f2af2c42d1d61578e96b8774a9e3139ca7888a0a5d316f48f74b7b96f64ba2af0c57125cd51ee2c086dea16b366ca3d8d9e82d3064c0b44fdba13242d40ba8fdaabbf047c00f8017019e0a2aaeed241294e) (ReplayFast.packedGroup 6 0x1c7438f8f172b4a3d522dbcf451dae16947c58ed70b0a04c42dc85c50b6d16e647683d702623af40d488c1119616e430ec5f10ce618722dcc1310b6f11cc7c34539ac623d14098940d28f6092c21d8f228a6f58c42ed8385026238fc7178ebd281a23b429b85b90aba157c2da85b71c86392c31886d5181114deb188e2f1dae169472384cb06960464261876b09aa0b4c2c186a91c9e0e1447683d7026250341158ebd0352176c71f88dd0a6e14e471b83a70cee38ec21d8e4b0e3e1af447088cd0c3a59ca46ec1192c6238bc2c1817d1c4e3b5c2d28e4709960d2c261876b09aa0b4c3548e4f0bb638fc71b81131dae1614098940d04560e9c71d843b1c961c7c34e86bd11ba1ecc2f8967388e6390ab18d631073a0e9471b56318bb658c471f45db823215dc2ed5631873e3e0aa62c7690b525312b0ec02d279905f63b58769069658c2098c17d02614fc626f961ca5d74bac9f856398ed258e270ec55f0b164eec958871d0ce23872b1cc5ab0e2104c60c38130abef1da439e95c8aa2b1da4a8a55a58ed21d9cad255d19c6e0e9c71d55c98b5211bc38853f18ac20e949f8547b8abe3e323a4c7690ece092c3a4947aab4b092ca3d471986761c62a9fd3fd0dfa187aa7fc3f311d950f63b487110e26114412f85309dc73dac7d483fd1f0539f63758fcc8a6314c430f45db8ed61da41a595a488eb3e2c2048e7c87770ffc1fe8e86826338ac77881311e2e3b5c23a8f1b0b3e16947938f2f0bb63b5c2d28f2f0b3e3c9c1dd88bf116a3b8c73953e78e3e3c8421d8f3287773b5c2cf8f2707760eac78f4e1d9e4650f479d44759e3e0ffc73943bb9df20596795953f0d2a3cea098cef102623c6c0c48f270ac238ac1c68599005a01240b683bb0ce254fc79586791e3d04fe6638653198104c63b5876902320d2c0988f270aee5692098cef1023204fc715804902ca3cdc2cb834b02da0e9409885a51e5e11d495885db8ce219cca9f8f2a88eb0e940168049263504c62cb8e2b005a05b43b58769023215642be81311e564f9c46092fb279a3c7a0b2c34b02da1dac26a876905a6132c26188ef08ea16a435483850e361c442ad85db04be1c740a88f26827f05b43b482c7059a0a040c48e2b1de23c9c757858d027e3cdc70e94ff1e2e57240b28f1b0b52037438d846f1e4557262b0876925621724338871d2a7e4b74ae48f2a82cb16340248165117d53fe76b85a31e5e132c08c834909861dac26a82d30b061aa478d83fd1e3d38761d283991e2e3c6c2d48ed6827f38ac7788eaf03123c9c0b682bf059a4f4445a88bf1c3a04fc1d683a51e463c5c21e96391d7504fe70c8f33027e036474c53e78ed21d9c2b083a50b92386438e947b1e6538760c48f271de205b475793d1116a22fc40792fb0b1a38ac10181c31e56396ca7f8f1727ce0eb41cc8f231e3610ec70e8f331e5e1c7c2e253e78aba3bc475793d1116a22fc370858d27ce171c70e95c98ce63cbaa7fc0270aba53faaaec3e126e154fe3b587672a7d38763b58e1caa7f070caae54c588de1c6a2e2c55d0ce61712a60cf99073238eaa4dcf7b1eba0e34729543d8ece149c3d253e79de23abc78d87171e6d4e2e9c58e3b1ece0e347a4538ba71638bc1cb8f3ea7170e241d18e32a6eb11c419852218e463cda8ffcf1b00ae3bc28f4cefb00ae3d8a790c7231e453b5e3b5876902320d242c1855886a715941ed83528b9b0f6c2b385cd084d352e17796788027004c1ea40d78846183c06b4d0f8ac20e2c9dd4cc58b1a1722442c6750be206bc30e486189de2214226427f8b1a09fa3ebc30109be59ca3dfc6551df91dbe17f84fd26a11ce6043953e8e630ba430880d68d670bcc276949a825b0a941424035806a15b4096464f84be43ba29ac64f0d6614d491b46b3872e0ea4917464fa09e411c1c7903c8a5b14b4917920d073648da29ac393249d14b62969221070e493a296c36d071e14b21c1c73b0e6a409c39c87350e7647a429a83830e761cd432791d3077223ba327c7350e76477c1ff90b6819b00ac06643838e6a1cec39c91e9204e0e0c29ac0dd22450e0e39a873b23be472439c91e90e6247fc8138ecb10ca1f5c29a80e10c9e0e0c1e0464f8b3a23bc8e9864f0bce1a341fe91fc8c9f012c016816d00cd05a6170822f07fa0c0c0b4461f8b324e2a29ac73b0e6a1dba296d219071248ba1f6c5910f650386a1e80e0824b048c40f40e181c2176c2b885d90e6a04947558be8824b1cd439d857722be1cd4398873b0aee15d407083ed024a048c07085750ae2156c39d87310e6a1c748ff91c923ee4af442f8861119a238c35c85350c3e0f8483943ed8ab61c748ff91c922be00e429687bf2579038639a873b0aee15c42ba83ed01c247248fb915f0c1e184413e40e181c21cd439d85770bb6457c359864f23411ace22794c1216e474c0f2840923f9193e0b7902681c30fb439a87390e621cec2ec85710aea03848fb860f1e4236d2070c6e10e6a1cc439d855b0bb215dc2b8857507da1ce40708cc51a1e1c2c6a582df06024dd45278a51064247248ff91f722be2134359860f0c064a5476b878910b6193c3d953758e6a1ce4398873b0bb215c42ba80e107da343c37085d69a97344c2eb8d0a9a1f47dc3078f211aed3316115855b239247dc8af860f0c2200e49ba4c5b85be4f9a5d0c6052515))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c0208f831c5215f44bf81311c3a43841248f1e92ff06a42e886e300823e0c2b085371f0e25fc7c585f10ce6397c1f092f729f525fe37180411f060d543b5897e9c53158429b876b0afa3e1c72f83e129f6217c466897b035218747c5897f8cde3bec0b98e3692f704c47668f1e80831b8c46585772aba15dc37185d111960db429b876b0ed204647c380411f1616442f8897b0ab216742d08f8f1df647a472f81130ace0d0c1f094fb10b64db43d9861f27ea1a7437286f31efe3e343a28dec92f71b8c7c380411f1617c42e88567119614dc0988011283e06a472f83e129f62a6442f865329c1010637180410d163e52020c76b00811b8e3b583bb0dc6166c34686648dc7174437183db07ba232c2be8e648dc71b8c1ff8e808dc725ec465836d0a6e25fc3714d0f8e9e1e9a4bfc3bb12f651ec465863b06aa19e478381731c8525ee1dd868f07fe3a3a337c1e50b4e19ba4bbc58b0ac2547a41ac8cb0af91b8e1e18db08c771dac3b388348c63081c3d4457d8ed61d9c2be45d19e8a0ffc73a435586aa232c3b587670ba23d3c2bec57d1c5117461aa8f45119614dc09885d112d22f7a2e8cea306aa232c29b81310ed61da43b381190aee18c437185d11eae16742ac897f12da183c4bb46319e8a1dac3b489670ab2166c31845d18aee0d547a281310ed61da408c86e30c76174433a8f530b3654042ac463b823204c41aa85771e8a232c1b6863b12d30f7c72e46e39e8a3d74345863187fa3d4a2e8c5d112ee18c460445d18bba17444bd85588c771c74370876b0ed2132c3b384d112da39542ac847709424bac7ae435591960d0c29b81310ed61da43b3811906aa00dc31d85671a1e15dc73083db17be2fd44b6896917ee4dc42ac885b0b0a174c2cd859d0ba22fcc5f886750c063f0c37187b29cc30d5404e8e611d43540c734c7491e3d398604e8e1d898613442264d0f86aa027426184d11a1e16042264d0f8c76159c1aa803711960d0c29b81310ed61da43b381191cc2343c7c183db17ea25b44b48bf726e22fc4301855910b619d42c288b51f521ecc9c285a31e063eac37a90ee9a1f398431d88cb0262343c1ed867917e1343e2c5863b0ace0d5401b88cb068614dc098876b0ed21d9c08c8e1d1cbe19cc1f094fb1f162fd44b6896917ee216c97d86030ab223043d985a31a1e1b8c7c74e618c760d5401b85370ce2387431d88cb06da14dc0988e691f0538762b3858b0b8e230497d93cd0e8353ec72f463b86aa232c29b876b0ece1d047c3857d0c7619c47528f830b164ae23a0c355013a540c1aa809d119614dc09884c309a211342c087411cc238747508bdf09562fca750c1310a6e398470e84151cce2f9c2548be29ccf12ac2538c029cc3127424d8bdf082a2f8a70ec5370262387472a8e6117c2129c20a8bf89cc31bac5f584a7082a301a72acbf70dd62fb270ec5810ed61d9c70e8e298386190a70ecfa52672011a3a0c76b0ece162c95c86710c763eec3a0864f867a1e9a1aac8cb0a6e04c426184d11caa17f42228e291c3a00cc1ee8bdf12da2fdc1aa84ab093a129c42d92fb17e62fb45f788b511821bac7308e670c9e162c20e8eee9ccf1dac3b48767023215dc2ac859d0ba218ec0234e618a6e3984ad2864f9f5658e438a864f1e05387671481311caa17f426884c3088a232c1b685371cce3874734c3db07862f7a730c58b0cf24ac270ec1311d4204c42fe8e691cce120c29b8e171c3a3982733ce672b4b15dc29b81310ed61da43b3811907b62f7c4b68bf709561274253855917e62fb42ce85d10dd61e947e64e29826239542fe84d1098611144658537023238a47c185772b4a3e1cae483e11cbd57263b587690ece2f7c4b684ab094e15647ca92eb8ba21e92714c1311caa17f426884c3088a120c465853725d63e1c72f83e117be12ac2538e291f2a0ce478f52eb826217f47c685370afa4f9c71b8e1da5d63872ad2c5772abb1dac3b38ea50c7553ee019955c9d4b1a447ca4e678aee1dac3b38e650c761a141fe8e669d470db41e14ea1a7ce15f47324e559d36395446585370262130c268844d2a0616047528ea31d4139561ee8e549d4b1d145ef8bf317ee12745f693390dd63a92751c76b0ece162c72a8eef0ce219e431d8ea2878b17741e247198e9e1c62a4dc7690b5609ec389547b8ed60794a7d542982e63c4a9f3c03b28514dee19e87aaa59f3eb438f8fca9eab195c3318dcc91bb1e9472946318ba6156229bc3850c6223b429b88dd07260e347a248dd9c6e0e1c7174537870a18c447685371c663cfc1cf8f629197135426183ee8c6314dc46e938b119604c41c286310bd61d2ca4d48dd91ba14dc21e8f4b9e9638cc7b183a91ecd237646583850262237431885ea9e973d2c71b838f1c753d2e1c983971efd18c609884d5098618c475e83ee91bb232c29b81310986134446e940d259e4e2a46ec2bf09860b3426886d508921d4412b463189aa130c31883f29197232c29b8e3f1ed60e4c7c148cb8a6e14e69bd8e3707323d8a29bc5372c62176c1c285391e96171647685b782621354261847307e514e6b18838507560eb429c85c50b6e05cc465930d1de5232e08c858302fa3bea2e2c71d0b72171438f93e72b4a3e322e2c4cb06960464261876b09aa0b4c2c186a91f1d16e638e87691e9216e4ae48f568b73) (ReplayFast.packedGroup 6 0x58d449b472586920d3c3f592a129e623ec04e86ad08991c6624186e3149a1c642738a590a2e1c94454483589061b8c526871905d6139c529849b14b2145c06b88a914be1c963f58edf0412263a38cc4ff14a6126c38c46e38dc61aa4275871989f22962371c4e706921aa42758a592b26145a354c34d06920fba337c34d069213bc1f7463b86960d241d483972405115613a84548c6314f42a3863e8bb716842ba916d2675011602283ab00cd14ce025802b0a6517462b185c68b8b046c2ac837b0022505a2e1c2e90c22137c3ba45678ace53ea2dcc5b715fa16ec57f45b78b7e17045c6457d8afa300c70285bf1b8515f62be8c010b762f8a2bec5bd0b8237021a9d2fd09da043201cc039257900fe2768d4a800700fc78f800306a515863838476826322a49464003807e04c40018f8c826300fc73440038ac2000c098940d057e0b34356843d04ad1586169803f1f2914de79092211f3d059617592c52a35011e148933280831a749fa88df0d7900fe0988003007e010402384731edd011e02380030b8a0edc1a940478082059201fc041000604c42398e431e560104001813108e6171476b8ebd007e3a0c1a98fb3077a12ac7d283fd1f62169c2d18f070412011c0b9871f1cce107460442d38a4e1c62020c04100063b5c16985db0b3638cc1fe8e4685a7000c2e2804105a614dc2be8561078d15f625383c68ac31d9c25588dc85a7000c2e28041076e0d4c7154041800604c475e8209008105f6a86940e8083010400183530b8a0b4c76b84cb09861d9c79385db0b36174c0be864f0a510b4e0208131000650342c183490ed6135416984cb09861d9c08c85af0afa0f1c2b086a90a520cf43d38353266515f62e280028ac3132c00183490232160c261876b09aa0b4c2d78041078e1aa4098940d0ece0d4c99987a51e750d4e0018583007e04c426184d11f6901060018ed702621d9c02083bd076e0d4c2d385370b6e586425387a50afa1584a148fac8afb19e47d6456197e20f7c7354537800604c41aac2091d790d4e0018041076e0ef430081311d7a1d9cb0c84a702fa18c434c417d8ece1e9402ecfc907fa3dea020c6010006135426194fe800714dc098811900061c9402085db0ac20d4c2d6844f00ba05f412f858111f24c3498383c908a211bc1aa857d1ea6100c73a457dac3a216c97d8867118215f47df84031d1115f62be84031f86162441f457d9d0e3a2c38f885c86a701042ed800302320d4c1aa834b0ed61da42d2855925c21a3c7d643559d02100c7d443538ac21c9400185370cf20d4c779858d02e6012477c88bf116a4ff44b4825f0082176c465853702622f7c5fb83c9090653142dc8f5717e61bf42528bec86a7000c2b0867900821c9429b961d25f6230477c8ef106aa3c342be939b06a61c7c77f95f71e1d15f62c48f0f2bee1b8a2b0c0030ac220d47a783dd1cc9158646585610afa3d3a2b0c0410bb6232c2b0857d1f491586392802d0082176c00185d10792232c098856126ce216c97d88b51182170c5fb88350ac2170c02087250a6e18ec783858d009233149fe825f0dda5314023463b8ac2170c0208537023205f42c08fb31c32011cafb8f2a8b8701043928003119614dc09881730afa3cac78383552bee017447c8fb3008e3ec42c4871f0cee170a2e8c0410bb61c94465853702622f7c2be8fa502e64c347834041919601042e8857d1edd17460208f3f0ba23dac2b080030e4a0f0c1a088cb0a6e04c43b5876707b658746d98a4917be216c97d817311823c6c77b83550cde3dd47b985f10b0e553442e45d18e4a010479f802d0006232c29b81310ed61da408c85770c763dbc2b383db26e2217c46685d1035225fc7b9859b12f615643388a4d26f23dec3a583c092ff19d49e345d180823cfc001863b1ede0f6c392802d0a6e159c9b8885b0aee0d04098876b0ed204647db941f002215642e88f7504963c6a392c0410e4a176c719497b8ed61da42cd8559150e1a2c7bd463b8082176c465863b0d223dea392c0410e4a38ca3a4c4031cf11c9646587490afa390a1a9c3530e4a4bec460939a8e931d241a580030a6e04c43b58769023238fc7238e2f0b4a15642c08e4b12f6385c33c855d22ea4bec46085c30b1a389c02e88f892f71c7c3928e4f1c7657dc71547498006100c70d47418e9a17922e8c5850b3616742d08f731eee3bdc2f8869d02261eca1aac1310bfa1d22001c8cb000615f47c340039e3e01047b185db1f0625ec7c683551e8a14dc09885d11df6113c02e827b1f1e000c47c8f8a8007162434e8561068217c442e88c125f650cc00192bc8ba301047b185db1f0625ec7c683550ba23d142b0853712fe14f470e8f8b0e82217270ec5db1f06158429b8e1d0e83230497d87409c3b16343b585c30ce207c4333497f8bb63e0c2c681130ac20d041a5853702621dac26a876905a6132c26181190d524f9c2ac8f8f1d36169434e8ebf25263e2a4bdc1310bfa3a823a4c7492a0517460208f630bb63e0c46585371cbe25fc7c385d112f63e322e8c5d11e3d25fe3b587672c1117461aa8f450ece0f842e88deb12fe1d3c7ca497f8d5a1b8e26184d1088917467a2856129f64bec460885d1f160f8435684c309a23e542e8874f0889174663286110d1e37921aac71f0e4a3e3c78f95f71efd010646583550ba2)) (q (ReplayFast.packedGroup 6 0x1434296ca71126e0ffc1fe9298887f13aca6f4037806e04bc1c4c38906960d341a7843f00d6149c28f8523070e3de47bd84d8887f0d2c1a485c5087e14b22e2c34b06924e2a296c34b069226dc296438986960d341a4834f06b614b42928521271610fc26c435b8692149c28f85231eba3d64960412f806e04bc101c63b06960d241c4412f806e0e142a5854306961c94097839f070e0e74101903d0f6640e2101c725006e04bc1c3839f069640da097c7250bd204bc101433f874a53b2101c5e905d615442a585430aaa296419f87f3121222c478e899904062ae219fca590bd215442a585430aaa3b7c1008998825f05b41a4851b11521fac950833f29e638d447d951b005e15ac30083f106b621943e18129008656344ec812f132208342e2472586921c9490c834b2406483c01b83850a96150c81583990f664842392c03706960d2439287db240e20061d590288fb71c941a4834b006e48149068543070a152c3d9c74b0d2e178a392c03706920e4c819803707220e4c1a4902f006e1c941c983850a860d243a5933d07fa40c2392c393069240b22f4c03706960d243d985e907130e24814838f20550e261cd8389206917a61c2854b0a860d2c1a485e9207e40ac823903507161c922f4c3850a96150c1a587db070e0e7481b903d0bd240e23edc3850a96150c1a58349206640b481483910bd240ba3d9c037070a152c2a1834b06921f6c3d988a90c76146c1cf83930756483490285e9240d18ee1d1863a8f6700dc1a492a10f66546c30083f100ca25b23edc03700ca25ca3d9c037070a152c2a1834b069225a419f863b2432480c1cc920f0e4b533c2f4c74b0bd11b8e42e94f28d1758dc76f45c591f61ab4a79809d0eda15442a18349035218f476f85c32aee2a1a212c8a90a3510364218f6c8653045408b87ba8623139c425951a81f703ec4dd806b8a4e147c2918f911f2a4b0201bc6e3006e129c21240378dc601ac4bf83110022008400e8019006e13bc53d833f121e13142618ac906521b8c255868b093a4f7454f8a03295217144e1406b806e2b2419486e30e4a103448784ab0d16127454f95330dd62514a48806a8c3b0bb42efc221051a3a522e2c4e70aa2152c2a185550bbe241c3e58edf1dce17122efc5510a96150c2aa88b110b217164cc819b13c110361a4834f10690dc635693de86530ca401b86e3093a129c1b84329806e0bac1a4842511ba213c194837189fe2a7a194c4f50652141c4a24329a9de03245018e2500d70414517403781f6139c194806b006e0d24ac9406b862201ac454833f8fd64a8471a83e12a3501ae07d84e7065100de07d84e70b8a246c18880fb0dc6139c3b0833f0692229c45488ab10fa22443f592a10f8e53cc71a88fb2a3600dc2b3856b06e2237442d885f151a120c24e88cd0fb61abc53c809f09ee1ecc03c806900d61034207888d0c3a116439545c58a3213ec54c4311862203ec55486e30aa2152c2a1834b0aaa0d242e284ab077e177455c8ac92a02194c90a45c5862203ec37184e7069217141b8c4ab11b90c4607d84e706220dc471a87eb0b8b22a4194437181f60c441b884e709f2146445488b325421f34a8d860106920fc490c91c506760c9c510437181f60c4403b8d4b06e22b3c10489a086e303ec188966901f62aa4038807700ea0d2490c84e7114e22a495088fb2a36216435783d90c1236cc950951b11f615943f594f301f60c4437184e70ec2177c1a5834924063d047a285510a96150c19f855509f222340488371008617148d1811300ae1664a4a43718122044401a88010f620dc442145df86960d242ef4db38eda0cf43d74d4b85d6139c06b8f1d0c1e12e44254aa9869248647a28f41136d0c4618889bb92fe1b8a433c09d29e50c46371849d01f6219c54f8abd069615541a492032176102490a8311242e1bac56448678692149c90c40fb8dc6219c554897f01f612ac52c897f01f61a2c24e84a713752fce0828944937725a44878a9f0a960d2c2aa834915921c4437588a507fa482a345c4a7157903ee20a897f09ce03ec4548bf281f725fc2738bf3114e22cc94e87cd1a960d24950951b0c020fc44bf849d14f212ac54688fb05d60d2c2aa80fb08060ffc904920d0d160c44903871f241503ee07d893b1b6607f44dd4db3820a4dcc5104d4ba5420d24a8d860107e2232a433c6e312fe139c1a48867155229645f988a92542546c30083f111961b8c4bf848310ce2aa452c84e717e6229c45492a12a3623ec2b583490fd638d430083f10ace12ac546849d09f229e435794f3013e246c42d803711220cfc6a587b380de182c3d887b3016e0dc437784649a970d24950951b0c020fc4104899097e7120c5244aa9894e25fa52cc66f14fd292627c8516936f148429292c092ff0d241a583c092f712542448aa892d30bac47cc7eb2542237e0b58e34907f125441f48cb882a1074543483f882a2a32371c83f14b2139c46586e30a3213ec53846e38dc60d2445488dd8fd64a847a394f2919720fc52c84150cde293241ac8350889219e1ee83db27f5217696f951a907f1b8c212c349069e13a42128835888e1c66356809d27bd10961a4834f08491b8e41a84830dc62934175871914be3c7447e89070f963b7c4c78a71252a51840f889b68e331c6441a84e90e4a1fdc08581071432) (q (ReplayFast.packedGroup 6 0x861c480fb093600821c4c0fb116e20fc09e84a7071224da45bc019116e03ec08684a70712294a45bc0fb107e04f425484a707122994a998a70907f00649ec40fb803203ec08648358a2e229c94a81fd0f312006914840924911fd6b0d928c806f4a54a34402180320432008c037003200840088349069e289c5238a3f0ece1e44278844d146a02740548e9101e651844fa82e7136a066c4c647db8ca62b023ccc79915d11f1616e814a8f7f16f49394019840a00623ccd40f13951df6270851884e308541384551892a584a1c5c30f0715152e14693308a8713ec77544a186161efa1e2c09d01e50e2e1469454869b0c34722434b89be5912035d01302de05d48dd401d86164e8a00cc019041e0d341a483ef134e0fc200cc10b027a128449d84a10a96150c00c820b041e179a00cc5510a860064107863e803301ac2509251069648b41a492130716150c0108019002200740fc820b116e04ec7d1896680d70f14250806b0c021f143cc88350ef91e663cc86988f8b083c3fa43c58c0212842a58543041e1fd42f385e303121e541e280428efb263c526861314bd12861a5834907860d2c1a484a107810f161a4925b13420f1484144a18fb615442a1820f0c7e128456f85510a8618fc2a5877d0e8a1f123edc20f0a96150c3a587c584161792337ca991dbe26b228fd04702de46ba250c10b027a083c465443f8f8a1dd21e2c1af13210d6e1c88800857b4b5c458406baa0201ac1e2813d0d1210fa035c83f00d60d6c27382bd15250d6e272806b80d6147c4988a47078a04f4a808a210cde0d6c56a944f0fb50d6e18685090ec60f1409e80fb0c8e1fa43f9929d252a03f43c78413079a286425d84a108b6289a035c3c5027a03ec1ad806a8a3f0f14083813c857b0f1409e80fb0a3e148c29395010ece4b0415e868925f90d6e1e2813d020e03ec323838906b6129c5388a4d126e0f7416e94b52a1a03d24e1c3012c7919be1e2813d00d603ea1e2c3c517e6191c270883f2c2a19ba41fc20f2a0119be33784e1078a2fcc27d86471dfa14641868e551c96210449843c5aa0219bc41f893b078a2fcc323810513861384b11483f8cde20fc49dc4150832293241fcbf30cde540432383c5107e0c34270946c907f105449d43c589060f1441f4bf3aa021a3c3378a99082a54043378a9906921a245f94e5586020c1c4fa4e4b8ec6191c45388a9252a21f43c687870602288451383cd1c5b38b42054e43860e3bf271dc7f12c1538beaf194b49c530bfcaa44adf8fea496a56ac98d1dbe28824d3c5510a862b7c31f47f58fea2b544d3861315253876b37851a9c2f0c34a364db3a99a488a4c2c5510a8618fcabc89849a970bcca4c483385ce20ca574c03715d12fce4d0925a95bf13cc31e4acf804200441a4834f27c202a2480c59900ae2402564c2df1e392b0601b8ad4957b13845014aafa53e53da3b7c41d0edd2aa624493608edf138416e876e939700dc4e5483586960d2441a94cf07162a7e1cc902a906b0d2c1a49203067e48aa2f4c31d0219080e1a58349040617a441a4973804200441a4834f09e21b344b94a8d90f222b2543c489016a06e253fd1b1115129ee20a851894f31254535d61b0a2d27ae01b8ade93b300dc94580a313d526164ec8edf130928be0b780429407145497a843493c3028c07149c3882a28824cdc417079a47d24b9c8af015211323e1c0e70fce21441914555ac6a02d4aa344698326021c83643e5882e0f9209ec13d145e0b743e1834d06920c9c42787eb01e6136c27283ef14fd04f62aa85430a9615441078ab903f2270c23489e10f86008400886690cae082c1028973027a266c09180a921e111ae0c98f0088d311a4105897288d30d241a7803715821d9cae784f12af21b6c55e84450c0200945648bf3069a0d3c26c94812a66280c54f8221051a0c3c234846b05091f0e04e87c2941b0c0450647c381461f0c4f04a5985be4e4a3e1ca590f852666176899884af0bcc12b4a5986920d3c36d84f10899283616c95a6937713c422349b7a58e03ca4d0d21907c2420a4ccc221051a095a4a8c2df1c49131624184e909e213bc26184c5006e2a4c56084251332146c45388a911664a7494a87eb0f9a10d44f589511396066c5748a0d275a3a4456f849f155d254601b899f147e04147688950933f0b749b94999882a2b02212c037152615442a183490c86269c03b8edf20ee422c3f583db084925fe27d960492db1fac4a2c8a91491246e185946c91bb0c0471e486582ea394a36cc6190db1217e9a0851290bb080c4bf8a1890970bfcaf540fb92fe03ea421c08721c9171617195bc8a5b14b420483fd215514b68d683ff215d143616e929081f7080c07d810b143103ee101834b004200642968a5f108603ec53587970a52142c2868a53126e033c05a912d0b8a44d2296c2030a5a29c2421c4ed106b00dc535452d8ce215442a586532b0a199448b87cd106a210c4db852d24ba13ac20b8a4c90871d9cb058a6a8a5b20d41a592c1136e143492e852d248520d61a580e91f1214b47b847f58fea2a1c30c899e8feb183c30889908fb700dc51f47c3806e2b023d9c4ed0e4b142c294420384060d2c1a48725205a40dc1c3903e8e4b0d2c1a4872507260e7c902472586960d24907838d245118ee27e83050fe917a62ee83be8b8b) (ReplayFast.packedGroup 6 0x3c0c0b7827b0056512c74042d38c9250ca13dc03900aa0b4c13d408b8ece0ce434787a707121c743a18737011504fe00185630abe3b92045c08b1e9619ac0e5813f06ae38cc71b83ff1c35022e001876b0b4a199c0e5827b027e0d5c7278e231c36389c2c48563009e05c4045435786ae158c0158175077622fc1b988b507ee3bea1ddccc50b9216247874373917e231445a828907ee0114737435780063b147728ee902e60fdc9bf8e18827f000c76c8f031f563a042cb804f1c7e05bc09f427b830a3e0c7cc83a91c7d0616ae883ab075a3dfa0a7c039029e1a3ca3d414f829e0154986818504f60eec33b8f72829f0154986814f1dc509ee7d483fd1ed5053e986814f030b11d47b1414fa61a053c0c0c00307fa3b841ab8e46829f1d247b9413fa886033202ac055007103860708cd70ca63372070c6630cae37f202ecf55027d01563a6818d262100e6354803907ba3dec72983931f2900e60c08fad07ba3dec79d805508a2017401c8f13030a58e45f58e7d17cd00e679d81811f5a063401c405d8e761d447e684531f4100e600881811f5a01747e4859b00aa11441ee8f7b00063bb43b5876912c62fac2ac855b0aea3d7401c880f21de097c37e871b1f9901761ee864700ba3e5202ac1811f5a0f747bd8f3b04f603847e4859100aa21bc40883731e26015c0a7818d0cc62faa1b9c4cb09a21ed424084790e7a526a02ac61f06e63c4c02a87b51d810386008827b03023eb41ee8f7b1e76000c776876b0ed2132c268859b031a258c2ac855b0aea3d7401c88690c3e3c4c3da848101c2526a13dc1811f5a3cec0c68be083030f747bd853107ba3dec0c08fa1072a162c79d80031dda1da426584d107ea3c4c2d385ad11d209ec399871b1ca63f2c22881752a0e4f5446445ad80221dac1ee8f7b03023e841fa8f130b4e046c1ca85af099613447e6847708a61c8c6dd86d10ea50fd61ca80031dda158c0b8805707ea3f34a8293d527e90fd602b80031dda05c41ca858b0ac6168ca1e871d198a054445f825f26da1e620c0ce531e76060439e949b1e260fd41ee8f7b073250f42d185319f920ff47ca418187ea0f747bd80031dda3f34729802b00960e640c08ec126fa22f20c0c3dd1ef6394c1cc80031dda00ac7e683f50b16158c2d7834302221d9c0c08f130c864eec2e892cf0e0219c412f85ad21de14c47dd880f10221bac37293210a76374c30588b88e030f747bd839900063bb4015858b0ac61c0441a86f10fb6541c9b79368906b14c43758d508fb706a42d792cf0e3a0e640018eed0056162c2b1834302221d9c37886e72a0e21a4436932128662314095860b0ba208ac7dd867126151c063b38dd30dda353a2d6c0031dda1dac3b39563035210ec4238f5c8303000c776856307ba3dec79d8279030216b2321c39900063bb4025802b263516b61cc858b17d62f2c37e86ed27ae541a1fac00310ca3bb21eec6a90b5a3e841ee83f51f5a239c21e8ec11d52036472943f587ea3e541d58e5287eb16b47d083dd106a3f340018eed087610f47e58ea91c324c9438043dd8fb639ac7ca8f5d00063bb43b584d509861d9c1ee83f507de09f45ef81a9041a0f8432147db9eba394c1cf8f948b5b20d47e684cb058e0b3426884830b5a3d743ed8ec108f6115c4758f13051609946a383a31ca51f6e2d688351f9a1f6c93e8fac8fb7000c7768f5d0ade162439183a126ca230401cd2fb007116b641f859f1f5a217441a883f0b5a167c4658fcd1f5a1c8c789848309960b1c16684d11d8211ec145845704ca358406d87db0ea520fe24188351f9a000c77684cb09a220fc7d68563116e541445f88b511de3b0423d93d111d63c4a477c835107e22dc465ce5300063bb47e68fad0ac654144609321005604ac11580df0c8a3aa245bc83f1f5a21761d68e52907f1dac3b4857506f64c4a41ace5311de3b0479d95f701ba3e823edc4431d511e662d1876925ba1c6c2288373072a0e0c7d646a98022000c776876b0ed2394c0ba816f1f5a3c4c08d85a11daa15642ba8f5d1f2a0e7c1facf5d1f76000c77682d109aa0afc2618e6b03920fd40d7917a8cdf10b424d8444898b17ac2ce80e10bcd0f86320857b07dd0f6e3b3874b0f4d0e263b38d0e869f00349e04349883210746d8420384060d2483e83db20e90d261ef83e1241d080e923908507ba487209ed40f252e3b42097c4e101f739ec010d34d0f8900669ce88a88023006401080e9020e04f427c82030712120c24f84e1025e145c45388a9252a1fac07d8a3f12e61b3400840fb8042041c09e820309f20e2424184e10a2e22a43f580fb06920d3c945809d089a1b5436689d8884b1f34aa44389840603ec1a4834f159e111a101c0fb0042041c09e84f901d2006410187672582143c4bd8e4d114e22cc1c492950f9a1094523899f13a1109600c940f0f8a26d21c4c0fb040607c445488b30fd61f340fe86a900322b5433795b51309080e00c8021020e04f407d84f909c21ea44f584950a2e229c94a879903e21aa421240fb8042041c09e84f909b613c427780fb040627ac24a8517084a229c94a81f10f31080e0108107027a00642788ae909de136c1c4885d04060c0446587db1df90e2607d84c4840713c410140fb89e2008408380190f521eac1018021020e006427887ab027a136c27c84831069)))) (q (q (ReplayFast.packedGroup 6 0x12c826808b22fe00ac84383df00d20142045cebd243e421c1cf85672702164a028c1af100a04a2025c20d03fa012c92f869724d5012e924904d02e646cca17804a809f05d4826403980724364025c3ff246900e61fe84032181001e01d94188003001c025800100720cf426582c70a4e14e49ba81030219001e027804b0b5e001c001818f000e012c0278051000200e404580070096013c0288beb0ece2fa40008483058e0b3426f84fb0a2e229c94a813f0dc20a0c5e594dd1d222f9c24f8be0827f001c025804f00a22fac27d800109061d9c5f484df0a2e229c94a82d1058e584c3c395a9175d022e2938be280ab137c27d843e809f00e4003804b00021d9c986804f0ce21a3c78d81811e3d013e293937a8003000402580070006060c7644001809e4c34003808b0022012c2b18007009e053c02a87690ed6046c09f815b0afe15642c285c91186226445f936d11824c843b384d1099616ac23b86ad02d23cdc78d93f508a600045f08dbf1b7a126445c815709be591465e818b11f9056e008804b0ac6001c027814f02d204fc02a811b028216bc001876b0ed20afc26582cd09a209540c2857b0ab216142d585c908ee1d6445f8dbb17ce3744688936d0a02056c78d84411a9a114c1838270830b001c79580070096158c027814f00aa3c6c9dd88c1264204a472d4169800e3c8a09fc0071e46012c003813f01163c5c78d8169030705d4715416984de38aa0a7c7690996134438e88e90a6d04fe986804e80ab012c0278055261a16bca608f6680ab0eb41ca930d1c65013e02581850096001c001805100720154338868f1d923bc40278e7280ab00e43b3937b00720cf402585af000e000c0c780510ece00e415f82cd0f4e2f4402a8bbf019b1b5412a4055809616bc0038003031e01445f583010ece2fa416f871d0a22015404e80cd027e2f2c10a89031e463bc4190855f0b1a21342e4929511863a4444c8498827f012c2d780070006063c0288beb0ece2fa416382cd05061c2c37085d717c103363b38007009601442d78003031e139c5f44055809616bc0038003031e01445f5876717d200e415f82c709860b342688253177e0154356813f019a0a0c5e58307029e1e845e8815189ce520a0a7c039000e012c02885af0006063c3b38be9059a0afc1298bbf00aa1ab409f82c709a2130c066828317962fac183937b0f3a1e7c5f18bd109be520a027c563009e3cba028c00300a23b2209fc76909861d9c26886df0afe111a066c72f276a111a028c1711de1012e0038e2b009600e434b8051067a0f6a028c00700063b240258039000e03340c1816d027e053c0a8859f00561a5c7998ef100924e34008856d0ed61da43b392fb264211fc9b48f17035215d402885591e56296c3088a6682a300ac3af8f331e3e3c6c77891ff0ada166403387d30fa24c8445a812b26d20a849fe83ff02d1053e02580390d2e1d9c39f864e827f001c79183a91e3d033634b93490bd6131439f8f1f011603347a583a9073e0cac7a440cd8986134479180cd06561112066c4d1099611dc2618f371e36114c5f080dd02de11147578ef100b2176a045c0031d9101560018ec91e6608cc74c40518ae21a4431e404b800e3c9a022c0490199001e01c800306ae001c2b1855d027e018c76e4007871200e40a78055011609ec1ab827f02a2001c12f80030ebe011402588c1117e4c8445a936d07ee0c0c19d80511dd200ac09588b904560854ae38839053e09ac06e874f1f3d0146001873706e61c54228861f1d9e00ac0e8404b8b1a1d9c025404586ae00e40a78055011609ec1c4827f02a2001c2c68767008a2304025c5c700a23312022c19500960d5c01c814f00aa022c13d838904fe0544003858d02264c840229432832b00e40a78055011609ec1ab838904fe054400382630b1a1d9c5378a690dda0ce42e48a17117e0b7c19088b5109a0fdc0c5d295281d012e01c814f00aa022c13d8357071209fc0a8800704c2098c2c6875f0ece1a7437386f50b9237446e98beb117e1d0c14d88b51f7e360c1fb81cd05be4ddc19040458072053c02a808b04f60d5c1c4827f02a2001c13082630ebe1d9c0228dd317d60ce46c182df064221340258c5d03da331c0cc8152809706540a940458b1a000c3af86ed0b9222fc46288b505120fdc32d81991f163b84015812b11720114170818a800f097c13f80031d8a3bec78581110ac619dc0d385870ba2001c02588c11dee0dcc78783bb286617c478386950cb237321ddc69d0dce1bd478687431ba109fe001817302ea3b120a8c38906ae09ec01c8055029e022c001876704fe3b8478583390ac61634024815127fa1c7445a87a7117e19c42e8427f87120d5c13d803900061d9c2c3827f00920f749fe83bb116a010c77488bf067219dc39b8ef90f4e1a5476e427f86ae161c1c4827b029e00e4001876b09aa130c3b38ec51df600ac33b85d111824c8445c81a91cae04a413f8f06834f000c762802b0b0e19dc0d343dd8b0e000c02493fd116a22fc70c83bb00863b9433b80631df23b721ddc58727fa22d445f87670ac617440a880518ce21c74028438986ae09ec01c8055029e022c0018e371c4e391c71186770ac605c40278e1a86e71cdca8a427f8d2a0f8431e404f83a6013c13f435780aa38fc02a8039029e022c7d480031db2) (q (ReplayFast.packedGroup 6 0x3e00b849b048e03341ed800f003e046435a825315c210fc4d4425382321ad450782dd05f6389415f8690803f03343a4400f819a005c2a2800f003e155c36f83db048e094a1edc017085a1e6428582dd064621340838776819b091c00b8371019a0bc41ed89a30f320b74af58a8f0a161b94568929115c90f6e00b824706e20334178864906e204643ce86b507b60bec2b3855d141d19261b8850b02321ad473f875e848f091c00b87db0c91091e00b8545001e007c2ab86df020e005c16e85670646213c3f5824715ca1a4438894f2848f005c16e8323109a041c285842d1d62091c4a647db86e20a441b884e705ba13a436a952b059a027442782d11c4a283a3dac3230d221e7e42786ad0fd6193ca79479986022b923bbc94d1d622b92388c6ad0c9d192616e83710522282417d832306e2005c22882dd109a213c94e87eb0daa1924388475f952a1a2c4d4470990ce096a123c709048a091c9534749802e1514007801f0aae1b7e36f80a9254d1cf610682a287b7046435a83da84a70bc4129473babea2282397c11f0232509a391c4e90a51055614781548e23041c4a642bf8d5a213c15f825887b7139c56b947d07b6094a2c5d585281e2712129c11f0232095438c825287b70bc44d4401787b60dc42a6811b002e007c2ab811f0b161c6c14880cd056e0a0408380ce8d6b0c0416e84e70d691c2618087108b170f6c1b8858b05ba1c2408385670e464e444aa47238646213494a8e91272624a2388c2dd023e046427386911ff60b42384c3db06e2162c16e89fb156255d4083893c8d6b1a44a2d82d08b17046c148858a87b70b7408787090e460c041ed891d15b62a94280827b0f8a0594348884d0aca4a543c694910be21be43798f648b17162c14343db8e460c0435a83db15551ad639183010aae153438882dd0236047c08c84e71d1a1a4416886ad0d6a02744ed825b056e041caef472395ca2b84273811d023210fc4d487232542546c42c86010dce27b2391c2dd0e4510fe16e843f0e47213ca7b871e887f139c08c87eb254253cc71a8edf2a3623ec42c809d035e2a5435689ed04b20c9c21f828f10a629b44c088190b8201940bd47098e122ac45079283109a4a74798871f820e2552384c3010f8a213494a870928ce50dc4fd45d78dd6175a384caa51d22281a380c85510f64a32373c2f103911b963ce8e7e8da30b7c7a687728d8f1fac21a46bb89fa4d72354d5e510991a46a9183228ccf1254a6e457f893615fa32ec4fd092a137c28b464f813a4a9a324ca0915564d7495384b10789190e27085308c3f1d8c0c986551c91176e27c93608ba312c4ac045c98e5251ac19345c7948604f44d845ad909a55222ccc32328d61caa2c9c6bb0f8916463c686750a31162e08d8017003e047c067954101a51626a0787f126e5161e273860106e5159e17f830112a9157608d811f062e0324385828a86e30dc4083810b0ace028c4e98925095215fc4ed9635253a21342ae456786e2041c085879d0146274c49289ed13c6156616e8653296a245c3e694f686e3042c083801f001e02a42ac83710ace28ec49684e709d24f7c52186ad061a54acb3a8a228acf041c2b3894d04f625522b3c2e305fe159c290852729ee14c49c9884d09ce1354af28aaa8acf0bfc0838017003e159c254857f1556033c05a967521d213942468a8f087e299a2bfc4e90e49159e17f82708abf13a4254852886e315644e9892513ce13a4a7987e9253a58d44ed83712a5515763e289ec8ab312a42ac455b89da39fc31694848ab31e4c276800f003e14a426386cd273114e63c987b28a6f1b34a95453185c656c226ac4e109ce2b143c98ae4819b047c08c80cc89a356e40f544c38f5a4bf2240ca75151228747468a9488ff452c1934479862a07aa23ac41728b905560aa9330888f447487b80d9203101062b280408883546407e443f89d20d7497f84a7099e111a1fbd3050fd10fd60d1965e87bb0bf41ee8ca48297052c758884c87db122428b43dd820e359c0828d3f09c20b741ee83ed01e90f760838d6707da10d467b81f107ba30ea1f6c1051f7a34fa1f1c4891ca10f7603b8d57020a34fc27781071ace4a2c04e84f907ba35bc36a952b1abe0f86244961b1ca10f760828d3f020e359c2708a7887b7519c3f887c48777138473d4389ab861dda1b9c2df28fd0d5e300957885a30b744db87c4859b1fac9509544857f0274b4242a1909e0c9a14dc4490c8a111213fca8d07c509ee180827185b2139cad8426f91121fdc722426b8fd64a84a7992bf0ee5098ea268ed0838f00ac0b780491cc64ff20dfc1bf038e0b52130c4e92cfa14a42638645089107b620b88d8805b00b41cf804928a1074612c8ebd2aed07360518fbd01dd069e1f88ebb0085065616f94f6831f142c44f418b917a11749fc401180221b1a0c2c0110da1060e008955083030044a0e416980223c520adc0110e11055e00894e4829f0044a6a413f802245c2094c0112729022e008935680a300442ac40238022008a027c34307d9012e10681fd041219c4924804b24c21a4c92f8051009e45fc75e921f209a421c1ce81732366478ca17865d11fe48d493492670e3e25da028d04d24be492486c90870756164c3e9828925f623148ba83ff243e48d475e942f22fe46cc2c685d080974924106820921b2) (ReplayFast.packedGroup 6 0x1eac5188ad7060210fc4ba82df0a9a15143eb894d2c3e520c24485e7082a1ab455095591505159e00d800f146110fe00d8ad1146207d456b8e3b0b150f569939358857f184415f437190f610fa199d35d253e4a0a189c65710850b1e27082dd0e020c9215fc41d09be4a920edc2db2521006e0ed850d0035076e00d81db2b72141415f890f122a4a8443d82c7145610743be42c787aa0dc451d811d0232546c45086010dce262215fd40f291626c4389892c80370b1c52195b90626006c15f82db13510afeadc8a4306261c4c4e6865709020b1c0ed8325109a215494a887b00360afc19983d5158a109620e925c857f56e452183130e2627340ed8107158a1eac27c841d0a363ab424982bf152a29b408fc6cd2ab1006e074811d023e08044c0894d0036041c3bd87aa8627159c4aa8313139a3b44a87929d0552101a189c9550a0e159c0f889a905b611040598928858f290c0ed95b902360b1c4e681f10e2626a42b3895505b6141c1c18441015602cc9698a0e858f076c32b82c72b72260408d8119126e1d348ad902102de466a163ca4305fa16bc0ed82010bc226a4536841b250e109446d41db862615bc2c687ad058e12044e687770cae08044d4819305b60c84426882303b6021c38f47778ade0b1c4e6865706261ddc2c68ae12b7215342a2811d023e17941088981100616f47d3877a858f15bcadc854d0a8a07d42f289810232046c80582c7054516362a685450b1a27340fa85e5129a26022c6cae12b720bf432b87bf040226a40c9858d24ea06348fe458d840226a416d816d0232463c08d91c31f8e158c2c685bb20be00ac024804506421f4c3e8884d264222d40a9812b042a4ff23dfcae10a9a15143df47778ade2b84adc854d0a8a1e9c3bb89cd0cae0ccc10087bf8bca52f44c0433395ca154c2a2833313511dde5728ae10aa615342a281f503e217944c089a90c7a16f430892708e27046c08e8f348adf0c4c16e9291062756e42a68545148628dc32983130f4e15bc100895d0bca52f22b7ca3b0aa615144c483338c7a247a189ca430a0a194c51b95b906260b5c17982f513a626242b781f51362503c0c98913122a52ac413887b13e20ccc4968841020e1dda2b7ca370a9a151408c895d0bca16f4091918486271d9c1894333810e064ca9043139486194cadc833325a215bc496810706264d14515456f9486194c51b95b90a9a15142ab813d0ade26c438989f103ea1bb44ae85e50f7d0cce08d811d01d20b14742892d03d6021c4d8432d865a0ccc968497b80ee453476f4977a0e6477c1ef91f692e701a43b743a5a44636cc92a83a5208d259eaf5899c87770f542a9854d0a8a155c4a38ab915ae4a2494583bb08ae027429b8aa090070cbc4b3474182da046c08c88030e823b0a4b3c01b0421253608d811900d5250608d8119238246340b7905c927b46d48c0816f209d13563b3820f041a046c08e81190d2e1e4426a900a9277138c1b94937823604648e1918f02de417a498c2e9116218649de406b80d6404c8a78173230d24a61638a0e924b13a42538528923f184493c491d885a126c23d49038a16562a35ac767067a1ad247fcebd0076112a392c79d0e4923be3759467091e50b2475c793276d23a62c193e691cf1b543ab48cb89924d7a464c4f10d9a1e44b30862b0c421dfc3a982b90b9e3b4c02848c58eae0e0c3ae40d3885a53aa006c00d0016034a461d3e91d7d15de2cd857703124272460c2e92bea1dd200fc01f086922fe16e9360917b02aca0148bb85ba2134427929d0fd64a2406d80f2916f43e406c901a913f39145f6486f8c72231c22183f090cf1de41f848658a02594a42ec30b295d06fe00181be8ab71e5c2ad439d85b24e4a1a4c4150691001e0018006867f0e7419f425385ea094a342c6852bc114de2788536831f126c0c7454b861e152a337c4e90cdd08ce279965c806b08cc01a48598c523d42423c2e12b8505260898148907f0c0c7c2483985d64ada134c30304d120d615695a082d30c540b4480585c250223edc0031f391aae17493f283030a440c04227844e1aaa3ccd305114d1dee3b395be8eef28ac1f18a228edf00c44029368817b085405e456f862a171a016c56f00591d7e272963c8e8315342a287408cdb19b4a5b4749842a5732129c11d0232094a397c4fb29ad1b7e16e8ba08d6b0cb49e492d08c9313b4316855b07e210ec3bd44d5854a0a8c1798f3889030c0417e89cc88f30c5414541cd85ba07321eac6b306e10b1e08d811d08f1094e31c81c880370adc08e8119039207c410085530a9a22ec19782f9058e0b1408d811904a613542908525003626c44ae8a31125a021c32b8fe9048f42bc0b790a48037154c2a685450236046400d800f0c721de43c983d5048e179426c82dd20160c94152884f0e5e1fac04e83db085a120226ac11b023213543248923123e251c4a08657083a46b451790448c9315744e2876f137d1576283808708fd13564d88a31125a28ac0438657083a434221fc4e12519091e123895c87b70b7427280f2857f0afca30848915890afe55885431535094e0f8832f0c020be4083831304a60b74192884d10aa4a5443d858b15ae2b1426a928c84a728c45218e9f1455091e300897513023a7ca4b897112d618e400740cda8e252d200fc7eb11520f8a00bc4950bb5))) (q (ReplayFast.packedGroup 6 0x114c87991011fda015c0b790ed281a11cc115804121f5114e169803b0a761d342ce85a121e6015c87a91011fda4fd49f48eca85a714ec26a80570e3a16141a1873f0e9a00fc2e985d50b9e16742cd85450a3e114c9fa886910d6037c44c889d09320b4c19e85111fee23b475e88c70f55147e2cd859d0e9a00fc8fd851f0aa5151602b80df204a405446193f489ab1d342d080df200d044611095fe807714ec1a1873f0e9a1d2c2ce85a10b36161438e803b233613548cf9195233a401c8a38453022113562cd85a10e9a00ec8cd85d50a9900ee29d873f0e9a1d2c01f85d50b3a166c29e85850e3a15149578557007613548fd45578e9a1d2c2cd84d523c500ee29d871d0b0a14f42cd859d0baa00fc3a5874d0e7e1514957803b1c42155c8f991f90cea47722abc53b00ae08ac3a6859b0e3a135402091f08a8b14bc2a28553a04a05bc8ae454580ae0d0c9fa845310d221ac44e82d322b6102484c42d3822605bc81090230d3a15b416986fe8a5f406c0b7915482231a7429781110ada21a44359433113a27fa01dc03b2b3914ee2cf85a10e9a46442a2859f007e1d3429d85d50b3647440b791510a9b00ec26a941e8a8b167c3a690168a771d342d0859f2322167c2cd803f0e961d348e8873f202e05bc8a8844b0a3f175475e84d58ba6173c0f8805c8903215443d884d252a0c0427d84df0b223bd201fc5d30baa2fac2ea85d3007e2f8c20e85d50ba600fc5f1848117a2194c270961489a3138475a44818baa174c01f8be317d61074ae784e117d213ec3988519173a229c0f792950a862eba084ceb30a8500fe2ea85d317d600fc3d0879317a255a45f4403f8baa174c5f586530baa174c2cd859d17d625844b285a10b3e16142d792812386490c02b848124fe1a7401f8be902121834301889b0a7621b4408953e82132fa45f5810909a22f4201fc03f0c0223aa240c5d50ba6166c5f587470901134616f83010ca619f446988d5252a4a84a8e41098f4204243298bea82132fac94091c324861c5c084940315e900fe2e985d50b3a16842cd859f0f261acc5df8beb09a238c45ce82e10ca64a445e8803f0e8a1d1c8fd91d12336478c26a845312011356329846925222bd40848bd089a317542e98bdf09a2042c5e844d18baa174c5f585af082e5614329867a8903194c8fe443f820e2db21ddc60f127504ae9c4812a8673167439a85e2865f15e42fb8050801f003c4644011801e0042196c00f2c2d061600781848307003c0c14181801e06020b4c00f02d1056e007815a82af003c0ab414f801e053a09fc00f027d022e007808a80a3003c0284023801e008a129c66308d1046e27995ae8123158c4b9401b86164ab2007c11b0c02006c10681fd0122256c1048959041e25741298971001e18b44bd896a84a7180400d820d041e02444ae81fd12b60bf4104895905b613e477a897d0c5a25ac20a84dd26a1046e00d820d0122046c4b884f9041e25740fe895b05fa08244ac82db09c2094c4be868b26a24d845d0896b0832120c04e956512c5094e00d820d0122083c4ae820912b20b6c0fe895b05fa046c4b884f909c20474b308978823b12549b0411b80360834107809112ba07f44ad82fd0412256400787970c9257ac4b54119a02205d48dc40918036024434a869312990246048801b02360464129869723810466048801b023a1a34196811902de3f9c201905882330464851840323110cb608d81192356010c0b7904284a7024408ec11b0232043e800810f236e05bc828410f82ea05c48074091823a024400d820f0f2e13540864091865e006c08e820f0122043c496801b03fa248c193884d252a503c4aa410f820e1ea2048c01b023a1a3c10481fd021e1e7419695fb064e1204426884f10aa4a54950887b04a627344e38919137e260c28295610cb2197c9f894910696185c1fc869d29c6226c5d083e301222112129c32d064e213494a860100360824a078ae513522b1430c8253152a10649c18a6c865b180400d820f041207f44d8898914560cb4129841927062852197c11d065e006c3ce80f9066b083c086432f823a006c107832f001e1ea2197c01b041e07f42e3432d9476186450e411d8036047449b868d1299047608c811d065a100c853432d823604742018feb02de42c208ec11b02320ce200dc5530a9a151408d8119003607e41028669065e0cd4196811d126e18f44a086750673147c021432d866a0cbc2a9854d003607e4334820b12b6195c7e28fc906590cd619e801a865f006c1058975066a1d0419743358036082c4ba81f9138a154c2a68669126e198c56b432f803607e44e285530a9a19a419c8335065e4b4456b86631e5d094e08d81190086094c0d790652102074c8374253a4ae46ac0e990ce823b006c17786b4803710fc2a2801b0aae15342a98253157228c408d811d05ba15bc08389470a0e0eec268456f8a8a006c2ab854d0aa6094c55c8a31138a0bf4192884d253a3b44083894684a710fc00d8a3109f20b74270858b138a0bf49a8856f082a094c541458b803613e421f8a310aa6153408d811d077619940f5456f89c20b7427c8ba112ce4d449b0809d15061064241956514b50eee16e82f906320c541928ad7140a213442788552ada4a7494a87eb10f62b2c1dd94908acf0b6caba443f80362b442b38ab509be) (q (ReplayFast.packedGroup 6 0xd1c3b1854c88cf122c2c841f3820e0c440f98ad912922b4c3b185050c1907ce083816903e629bc4ab82ff0826119c0fe89ce83e7141435a884d0fd213943b18347068a22243fb81f32c16253a0f9d5252c163b7c04389a503e6272235ac76309ca0d1c1a286b50ec60d1c1a2894f09c61c5e282888c8e27123424b8aa684cb126c1328ab30906104408389568e032a8c37fc10708222522373caad0822253a35ac5091119099624182650952126c08386928b8f171c37689fc8d27252c2e3893e84cb14243b18347068a099233dc84d0f8918361a3834509c6532c0ca45d5ab4625ba2a9d54924b21a0a188c31101f20f5c2a985d5090605a4208849b14a1175618880f907ae154c21085270a0e1752208c50308224d1cb1a45d586220b7427282ff068e0d147c985d48adf1d8c1a383450a02506c748431182d215bc272816906820d0c1888107129e255c49a83010a62249c359894b0b76125c34987c48a8b1d8c1a383450a0a15122b7c4210aaf041c49a431186820d141884467810e119a2a9c5570ade19c40b482dd0c1a19ec3c986b50aa61d8c5378ae3084216ec1a083431ec23d0c0f48f808d6b1e4c17f816906820d0c2848a6f15c610842dd8323092e1a4e4298873075d19ee17f84e5115e19ec28385528cf71d8c29889ee8c1b141c3064649a48a48a40f4920e8c1b2b9c3b1855389ca0b742a9456f868e0d142b78507152e1d8c4458915291515be16e82ff09620c94426929d252a0bfc07e80ab2c6a15ba2abc1690aae180e273876105be0bfc1a383450a0e175644588550649155e1a08345126a24e421083108a3f0b7c20b8602850b123c2e341698baa19c42ab831d02d2041c4ab83010a3e252c74687c5127e213c3f5857f0f4e173c49c84e507b614c404e8285124d147e2ab85d502d2041c4ab82dd094e147c4a784ed0f2614a427a86532ac1147e2ab8169020e255c27385050a3d180e32b88d88bab041c2ea816912ae253c28285570ec60d1c1a284e71112178e42787c48bab05a4083894912ae155c0b4944f12420c0425395eb0ab624e22e7c35d10ce55622e3c3010b230d1c1a185010dd6552ca33458d8442517a169c35d05a61ab4260935e8af30c0416f82d10e221a422abc10b0aad0f9e43c83e68aaf05a429dc107125d135635687750c0245ba142c6db254d05a60b482850a75119e1a183450a0e4c6407f416985fe0a140b484ed094e141c16e846701fa3b449ae8e450156273c5088ab30a1614a4191884f0fd64f4c38781f113563b7c54b835d2ab21de4942808a88cf0b74557428582d2119c3cb879b09aa28cca4589150ffa1424329940301561e4c51c8285143e13b4253935d2a6627cc512850b06ba55649e986d70d8a1de4387928500a11356286816908ce1e5c3c984a7159a14842c587c50d522a8a233c4a7021605a427685290a160a1418684d50ff21ff497789150aae14241a3834314ee287c05a858b2b0a119c5458a850dc2003a2abc4a702d213b4465852889ab232c7228a76850b129c0b48285030313b4294850b02160602142c1690f2e1e6c142433b86765612266d48b0677194c44042858a121d8c1a3834509ca2234444884d121e1f142bc4181830214243b18347068a2894132c7c509ca532a0c0c509061a1d8c05a84e5050905a60c08169094e0994274852909920cec27184d486770cec1328169094e06042748529156602d427a8761050a0bfc29d42658676155c05980b513fa14240b484a7030213a42948265137a13342658761068e0d14273888d0fd23b9c46589dd14ee066c76f89948aaf142418681810ec2139c142433b82d215fa142c347068a12ec3ff80fc830305a40c0857f15590606573830d016a3914a0187fd122a194ca078ad303fa27220b4c0f9068e0d0c19d8ae70ec614242c68aad016a155c56e87a10f3a28f45699635073a52b4a0187f9253a27a4505865525de213411082911392119c71483150dc226949988285030204cc02c834f2b323b6c0b4458d867616340858a3c8b1b0cec573850b094e1aa43e2458b8a0658d424787f925de104219dc5070675161617587a3148a0bfc348879f0329155e1a1848f09b6155a2bcd48b146515be54b8a771206524219dc761094e0d1c1a284e705d6223444487e9109a23f43fb94f31dce1dcc9ae809d0d5a0cec2b780b529ee4a9c512456faaf603f417f8a448677027419d957b13de2664508433b81b6036419d901a8aaf0d1c1a28503091e222444984108aa70d1c1a2854d911a2134a7b4545a83651a229dc10b148914be307951a8623183c188451f8ec20d1c1a284bb0f9a582a26dc453112e596a208c347068602d42304265868a099428383470ec2222427184db010e0d0c29484c91da21fec3e484110cc613569af8a9684cb1fdc76841c784ca071a24cc4a30e49095e110825688e73b9ca5292b288bf0d141a3888888a712cc25886eb08bd0b4e27793df013a4c8a089c62500a1015e340890b2969013e27687828083198c77e403f8daa503201dc03f0baa16742d0859b0b0a1c743a5874d0e7e14ec1a1803b008247948ca91e721f2478c089869d009e471c02b852e809f044c2b58ebf10b6192c0274057a81a11cc11591e10aca17c47b2404180761cfc3a6804121fe037c8114041807614ec3a6803f0baa16742d0871d05a6) (ReplayFast.packedGroup 6 0x279454286498daa5562306c20f0bc5180e14284fb09c20d1c1a294e3115229ea2f1c28509f613841a3834529c622a428c876327de155c3f985e307c612547738493144a28e44ea8a170daa556420a8a1e8bc70a141a3834529c6178a2a6c28509c20d041a286010c5e15322e3c6d51331155e14284e1068e0d143b184fb097515364d580771dbe0f9e1f387ee8763003c315862106871c1c3818050850b052c1a18a2d158e1d8c1a38345050a2afc2738717287d0a160a58343145a2b1c3e2854d0962052c2ab8a7d07620d0c5168ac7109a4a54a488603156e59ac55d82850dda171c54e460382962b1c1a19585145915360a5855714fa0d0c5168ac7060214c44ef95790c5a15322eac09d0a6d155e272814b158e1d8c1a383450aae1c5c426455782962b1c1a187c51459104603b89c28763052c086834382962b1c3b18347068a14141a18a7d09ca12ec3ff810512863b440fc89c08687052c563834308222a742ab8abf2b9e599c55d8ab70dd6123c96a83b1112e114a2abc14b158e14143b18347068a139c25d87ff069a155a208c14b09de2b1c2ea809d2786295c08289430822083c55b45d582962b1c282876303d22afcb3385d5156d07a61a3834503d117562ea814b158e180c55f84e70a89180e0a58ac70ca619c42ea850506860d14a3489130f92102c20d8a5706ba0d041a185cf241a0fc42fa92268bab052c563830d0aad171e4208a008b1753dc426929d272d161632b8309297115e639087728aaf04144a1454d8a8a2ada0abc50f02ad067e0cf819d244914ee961874886ab0d5480544db88be22a213fc341068a1374211827f1d59122e1ae83ef89820fba233c489154d108630888c082af055c08143b3868e0d1427e93ee84df1d9c21686cd2696127cad542578f2a29120fbc347068a145c0fb88a7055622320fbc347068a4d8415893ee82d30a4412b414b8296042c522810b0766052c51c853b03ee052c5128501068a0d1c3b18169143e139444487f7069905a60fb814b144a14040b48a1706860d14083892f061a09bc51e966b1466194c20d840b11061ffc722426f861a07dc0a58a250a021d8c1a3834509ce09ba1d9c14b0842042c1d9853b0686052c0b48a170916136a210c1f70296042c51243b383ee052c0b48a17144a122c1d8c763068e0d0c1a285010dd622520fbc49b0296042c522814b02d2042c50b8347068a1d8c0fb8a1f076210845198107125e1394284888d0fd223f476f898b289e28f417588de8763042c0a581f7143e1d8c0b48a1706820d1c1a18345020e24bc27285091112223443887e91dbe262c100895f00ca0ec41d984970b7e28e451984e9093107de3b1814b02d2042c50b850b068e0d142338a331cfe1b943cb8a39147a1414083892f09ce04f424b8889121e1fdc0fb84cda96a100ca9241f7829626cc0b48a331cfe1b9451c8a170d2e49142e081f712bd119e0a581690216285c083892f082314241a1834508361332143c3cf00a107a6a7984e7110d052e0a5816903d20a1c083893505fe162c16e832314a22134285842d1d6229ba188d2a10fd653cc38888fa850f052c0f48169093629442c5855683d3041c0f482870622255c0a5871d0d2607cc2bf8797129d07a6143814b0e3a0d041a189490b76106c0f486490623125c0a541e98a4e07a2143c14b092e052c14384110e020b7417f831110ae21d2208c2870afe149c28582dd05fe052c191884d10a621cc188842d1d622b62188c341068616ec20d83ae850f0a1c2088ab30afe1e5c2c28ae6850f141c17f814b06820d0c233813d0cf64a7494a80ff01fa52d474b80ab0c8e100c37087c510a621cc1d785c104ca1b844de85d50b8d0996285891c83d30d041a1922f243207a492a414b84ca2b8c0a5826502d2298c0838527129615fc143414b829609940b48a63020e252c143854d0a1615e41888acc86b31b6c4634287954e1c4c20842658296099454b84eb04ca041c0b48a6f12ae0a1c2468ab30afe1e4c3018ae6850f255c17f82dd08222acc2bf879315ce0b341ac42658296041c1328287127210442a68a77152215be3c9857e850f0a1c275826502d212a42b7850b093210b42bf87931d622134306854d15a518360ca860c8adf10440b48a510a9a2ab4b35831115450a1e132810702d20d0c254871f127e1c9437f879d2cd61b9c273827b246e15bc493930d288e0cc44958291050d1c960b4831112691c7e0838169126a13ac38f4265820e05a42748265126a123449f871f89320c444a442658a9a05a424182650a1614a43c9849915a618361888a6884cb1424241814b02d2183416e854d0e4a156c132871e8e4b2ab42468a688a9b1424273854c8623106c1884265891a2acc1328aa28e3f29749488a6e8c1b292c2468a7684cb106c132457995162b743cb8e7e86771e4c71843118a0a09961a18345067507ce2738578830309741be853d00160daa0a5c26506220f5c0b481f302962b643cb81070d6a15fc4ab8ae30b162aca0a5c1f304ca0c441eb81690602041c0c08a5d129218343c98acd08ce2a8c216871f2af2279428582d902951c7e3bc866f221a4a9a306c1810c191ad627487970a52131c36696612cfa4434224418184ca07cc3cb944f020e0c040c095eb1241183618881f3115e2794180859189ca14c22a6c2df068a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10618580409237127c1d8c3b12cc1246616d937290d7217ca07486789f6219c43547b19902183c64343d3982e32b427c87b0834b0f4c0d249038e6e1d3c23d4901893a4f4a47fc6531c852326a0688c891c70bac06b48df8caa246a2cbc5630a65071e2cb81c691b7124c24a8cc28b4713e4a2e446da5ba168c23648d9892a37aa464c42d137517b65bc967b1ab510ce2a085ec844f10cc38682269187010c80c816f232523068f7902702e6468244ed27d08ed202e075880a9137137c26e8cd091330854051823887430eb41d0902a912f12546d547998f324a3236ec6dd1085222e216847700b64f4a3dfc4951bd9158624f92d9085a55e444987bf06ea158238cc30105f62d422cac4f30021062e2ca818a8c5f556438c95668c4f0bd4216862f0bde222c3134895893e53aa449c49f085a13c417a86cd0a6e4d2c463914290af127cae98707893e1c1c42b488f8f2238c2317c62f2cc1222e3d5886309e20a6a443c4fd2be5220634e812a90eb410482286732085032e06580c300451636148858c90e3088414541298252008a1bdc70f0e1a0dea436c6cf118d0906001824090d71e343318cb5275a326a434d4cf067e2a7c90148678616594242dc5d30bb20142313d5d30c4e4d2a42bc42d030a0d0c421c3672d0104a609492f88c6b120cae946278c6a189c1a142698dda09a2408c14304cd144e26f84f90cae144cb3692cc900712545bf447982be11e23f8c35d094e0f023ecc2f50bdd1f2624a812e83634bcc16c82fd032606c4ae347c18cae4ee23dfc6350c4e01423decd99273e34ea3dcc5ab0e3509b613689108f6f15048a447418e821d223d8c4df0a324bc445847a38376070416a47a18c1e184462f479f86020bec6b2479b8aca1af635e88e30e891e0eac28b828d630c0417f8b8281a7034c358414981a605223bec0d30f71002606980088eef034c3e0474b81a61ec23a4c0d311351d16069888e8e83034c3de473181a61eda392c7f1281d1c860ce81828e3f0bfc17e8b268e2f3b4466c4713895a549a388c65f0f0e1654205470385fa14c215fc2e9057d1c06637868b1bad1bfe25796288dcf10d469044d589aa1dca365c2211d291a4e2ee8dae8cf702ac370838b191d18362de86828c07068401145e391424ad4aa4454d8a0e15322abc61912f5153632b80871da24c5c23a44b9896212e436d9579089618048df454586024a3c77544db883616fc94344bb909e2542248c4a90dc91206331956088cf0c0416d928f281d117e17e9350876710743299614868f1074398407b809a01ec1a0c7eb25420d021a2c2ff2c0e3b42118c2312b8d0d0606982eb09ce53cc07a8f1d011a00bc3ec4137826e490447f42b184420a3ca0342ab85be4f743f88e24850b1204b05427f94fe3ab212bc2b7211107de3fb890f1d2e55ec0f4c6e101560e2a0a5c6550b7a19f2069c2ab01a62b8c142849501a607dc559842d0296143c1d981e90556095c57141f7876609fc0698a4505562b8c14284e1090e07da0f4c27f01a6291416e828509c20d1c1a28ae70ec207a454b83b3068107a60698ae7050a13e43b0828509c20d1c1a293ef090607a2155c0d3050a13841a3834509f20aac5738761111a4fbc453848314f607a454b42ab81a60aac56c966b2cc2153454b42ab850a034c27c827f148a0b7427082ab083a0ac49a843b389f20a121a0c88d02d71fa445388fd1c6a05ac28c41e985d61d8414284e1068e0d1444681e911fa027447d87750d5a1804a22414b81a6052c4ab42ab850a138427c84db251909fe0a580d3020a255a12bc4f101a6052c4ab80e90ece0a142708347068a145c9f78e9d11520aac4f787eb01e655e436d809d04fe11341f58a968297052c14284fd01a613841a3834515ce1d8417581e90976222c22f83b3013a1fcc48388a9090603d447d87750a3205ac3568601288a2a5a0a5c28509fa034c270814b0766145c15588a711524a743f580f3013a3b9c9ae89ef142207dc36d89991489052e0a584f108ce0a1427e80d304ae2b8c2488a6f068202749e18a9704fe52fc97e8a4505ea212c4d5427f81a60a14300854d04fe2b621a0c0d3115e27bc17184f1050a13841a08347068a03cc3f487eb111a213c1588f5b1d4e0c8c22186cb1489095e06988af13de0b8c23382852b9e14dc522809d05fe2e820a5c257063a03e40a5810c84af034c12b854515c5119e2f18557050a119c14284fd01a613841a383452b9e180c25d87ff148a58d45594603850a13841588a8701a62aca2f1c0d315660a1427083b305622a1a2abc0d3050a13842a283b3056206e405a8ab28a8b125414240d38bc60a1427d84e1068e0d14a7188a90ec64fbc24184950926034c5318a7b251a2a2c56682d32cce2b72069c28509c20d1c1a2876309f64fbc24985570fe63b9ca7188a907c6120c2a2830d060e034c14284e10aae1fcc15380f501e602742f184fb068e0d14a7188a90a321d8c9f784831116241cae795650c06171c4f4816b13ad180e14284e10aae1fcc15380f5060e13ec1a3834529c622a428c87631116241c505816b13f1034e528893501a627da2a2c28509c20d1c1a2876309f64fbc24985e329c622a428c888b120e243c3c6860d0a8a2974ae786752a3629a22a2c28509c20d1c1a294e311520f8c2ab87f31dce180c30685451546) (ReplayFast.packedGroup 6 0x30fc16e898a804313ec01085188a2b145424a88970e5e4d0a08ec4fb060204724c6c49502f2146c17d88a90fd6251a330c6611c29262e17d817893130b6caf582af04c5025e1b28096930b2c5430c8b8e93070c04aa44981862a4e1a0aac1552afd25f60fa8af292f707c4020497983fa01024bac40923a525c645d93d892df0a44a10489985ba2264a7b496b892a38424b3cee71dbe30b211bc83125e6211c11b4963852642220b5c2eb09ba05aa4b0cee71dbe30c24a7cee719f122ee0fc8040857f195c15f485f860652ea3c3c4fb10be1e1a44dc6191c25098e76f80772a5d010645d889b19a6226c4a788bb008225846f48105096212d420e865704c62de24b0c89b129e22ec0208de9251a229c94e8ed112c1147624a851c9137253c45d804112d6259c66689632b9e226a4b1ceb512c5259e4b5804112ce04f408295cf2bf9259e45d894f0cc60c2c020813d12ce3bf24b5c94f117601044b58ccd199e1074b3488a7252a522c4b1496ba81e04f448a887b12ce146c24a810516e9259e20e810516e5259632a892a92c704145924961820a2de20a4c14903ad257e33184191df9257643c943a92b733c44588c2492b3124c663495789262c8a4aac49316d9253e1078040929b12542498b688a67158c1cc8532929725044a149498c1e184c58c49479dbe30fa4a1cedf1635250626e84fb0a3222a43f5893f094209fc582493f9dbe2c5249dcceb1662309427e827e9177105402088bb066e477a49cceb519dd24de27c8884926b194c59848bb867a0102245c4ef091500b60b7802c9133138445d488589ba29ea127c2e3113109061278240868f13e41a347138f3a1c4a2b4c3df0ad11c6617f871882ab0c540aa42cd85d60b32220c2ff088115a62b48884925f2dd43e48b7892530bf417f8b2492430bf417f8b2c87bb0bf418082ff16610d2617e82ff1655018617d83dc808324a402080610692248420c8cbb1b6a119c1048c508f7f25a425d4691810e5342030c06127b11206270811c80c31efc4948921008224e427c841d09c20b7449784810ec213e449a84510a621a444dc8cd3191a08242c68c19193e2544368963d1dea5584168884d109e15940d6860b07f2197c04f8153111208740304691894a10b4a758761126a0c8c348963d1dea21344278565252a208c3f5940f2516356c050809f041231a40c9806f0c16054c10e893689030b7466884811bdd24e6494892105ba138449a84f9023a333c2408dec926f05249d9840303ad1efe494892100821efc20e891b09f224be6f48ccd0cc60b74ab047bf92522484020841d09f224bc3df893585fa0c0466947bf89f2138429887bf0f92333c68d84672c1e31923dfc2dd09c21efc9b0492f8a3a333424a82fd125b138445f49218082248420a84191aed15465908b5d0aa22d82490c041124210546568b55027a363a493c0a3282523e617588f9115124860208923124e57e449084a5082a32b46c68d8f0ec20bac1858663281e243c48987eb2542209c0798e3511f61dd421680a1013e1594a7582091a72310c0c9806f0c161eec0eb821d0291248602089272bf210546568d8b09f21254490851683ab075c20181d4924f24a46c78cad0616249c33184e11256246c6c5492b892a51b2494c4150081249e0208923883a10546c448679dbe313a403c60f2b9501c647d869d1c6a546c03a80710c1218543a046d9a69a4d62020c04127b11986642868b1bd916ce12d86011e21168e627868b1b1d1456270851b114e22a494a87eb268610346c794dd1a71103676f8c33275a313a1e9cedf1dce309a020c04109f21384b0d851887630b6c7124179892a57ba07ac4f908bd01061d8804109f257e42288cad135e32dc1e68761197229ec45388a9252a21f444687eb25421c44a7988fb2a36027c34f85650c1201864228748808301841d895f9008203d4241842d29d634e46c786631c8503d627c95f91245010638e95f908a2010406bc761079a13e453d88a711521fac950951b11f653cc773888d0c2a1a7c04f840c808301046d64061876257e427c8061195a248428c406189f20ec40308cb705d60f4c06b8209196501861d8845100c203d424a8da90db2312a07ac3cd09f257e428a88a7115221f43f592a12686539c76f80f501e631344c3807500e2027c3b0877527de1dcc30486150d5e1d943a280090cc202142d14061879a13e41d895f908a206a453d88a7115222b494a87eb25422064a078a411b5a36ac44b87612a3623ec71a94f327de182430a86af00ea01c404f82010eca2f744038745001216cc0308035028e05e21d8c3b1195a219c48d84f909c2362c24a89238a2a24864539295281e363a433c3b109c232b46c484a11b1d0ec643383b1123632e426e8cb30ca6390c48fc84119350ec6433891f04121e4449084830761248627c84dd0a2a280c45487eb1dbe22bc613491f89ba2484420891f124620cc6d38e431a7d248e62484a1189d247e433850f123d248632b86631b4d247e27c84dd14f6229c45492950fd6503c77385611a1124761008bdc90cf137448e8cb5092a13e428a88a7252a32e44208866923b24746d584dd0081247648e849509ba13e428a88a711524a543f58edf281e0824627491d89ba24746d184a11b55247633585110f5a125428d88a7252a4974a0786571b4d)) (q (ReplayFast.packedGroup 6 0x70ca3c438b8ece0bc4074831704423ce4369819d0c3a073e14886cf026655f40ad818328a905ae010810503f21374b1d816b0912145c45487eb039e108c102893b0a3a252a0e7cb910a3a33aa0b5d63b1bfa09fc1028c7281af003c010816b039e137427d84890a2e22a43f588a710fa4a5476f80d7071607c462440d789ba13ec24485171152229c43e929501ae0e2e211860881af13ec06b8cb2839f13ec26e8d930846128413f8caf03e231120b5c10502d607e426e84fb0912145c4548071039e108c1028940839f1fac102893e82d7041427d84dd02d6168c24a81cf084612840fc8b270aa215e20e7cb7d07a615e20b5c10503f213ec26e816b08463ab425088a711522c9c94e87eb083e55ec773867a82d70c3c27d876309ba2df466b830d07164f6c1e98dfb02d60bac94e929512c65494a5a8213039d0e2e27d85172c06584c45480ab0dc21fac1c586e68c3b144430ac7ad115d18263b183cd0ca638b496a457989ba15e4059935d0c764a74211816b1bf5168e26e85a316fa108c25081f9164d168e26e967b1abe108c250827f194207bc61b45799ac6238c6af4551ab9e33621e9d5cf27b504469cf86eb1a81035e26e841510d50206a078cda801f07f40074071861a2a1a007c0710042020406b8105001e36641f188a90fd60442007c081020a1e4426e800f07c622a43f58209115e0f4a007c081020a536c26e8caf0616082462285511dbe145c3f48483252a498c00740d78042020406b874907c622a43f581050223082443340d7804201c4040811101ae0f8c45392951d220414a078c9a81af008403880d70101154645487eb1dbe1c02088c4dd020a15446cc8dad07c60bac2d188a90fd64a8477394f30ee6342404e86ad052204422a8c1050e3a137406b83e3091222a43f592a11dce3b7c1048c4d29ce261c60b80550ee6584c30486150de61be435e40d7820a1c7426e80d71b2d1036b30800f0c5618840ad40818a220cd2038c07109ba0084040810529b657b428b88a711524a543f58ee7081a1544433960f1a11154676f84dd1dce04142a894a9182e583c6444551820a503c657440d89ba0084040810529b657b428b88a7252a32d4a078daa810358ec26e8081092a145c45487eb1dbe10342a8820f197214745b04551841e3662206c081081a54cc375820f0aa11036104820f188902062bc808107c6229c94e834d041e2d72040c20f1b2901c6010808109ba0824038861d092a197c3979657114e22a494a87eb020a103230ec0710c3a19823a4c1051b31197e27d94dd0a2e229c94a865f2952041464d465f820a34ea30ec4dd09f6197c28c88a7252a187474881051a8118760828d948af315e45ca40818042082426e807101021874397965711521fac08288668e5f380c3458c728c3b125426e84fb1d3a145c45388a9252a1fac76f87012952308c609861d182d1c060828c448103137438083e311521fac76f896726861874641407189ba58ec0388661092a145c45388a9253a1fac95089431dbe256caaf8c7280e3137439784950a2e229c45492950fd64a8476f80712a6652a458240719dbe125426e8b1118e2306c4c9830d29a206e474b8081015a1ba4038472f8e020f8c45388a9253a1fac1a68edf162d1c063808dfe8cbf137408295ed1b5223e428b457999de380428ec309150d0fe616f83010fae582c203884f252a4a842bc9620876b0c0417f8b78858f194ca01406185fe3eba020c5bf00ca0ed2010c04112e20c64a9488410a1e1efc4bc8061004213841fc82c71ab60bec2988d1d0ac21cba163c84103e237a416382fb1ab20d1c61a43f98f7e25c402083192a5221044bc8061004207c439784e1076613ec27082dd0a3a146418084511502379c6318d5712a2213442782d12ac23bd494a809f0be2185cb10865f07f21bd43a4884529c5226616e84e109fa0bfc44c93608f7f25e40308041004222ec6c487bf12462d5418c952903e21cba491c4d11b1d1efe45d802112f201040f8898e8bef3b9c67e451d86024d3a030c4e1004222ec4b88979108214744bd85f705ba0c9c42a887b251a379403080168bef1d9c28780e91b161254270842d09e213642fb87eb1152248c28d45f789e2310c1738ee701e633f404e86db2af217dc226451d808225e401088bb09c207c44c7832710aa21ec27c87bf0a3a145a4c7cd8d18860d1c6c4492f925e2d524c6c7951a95262e32e92f10b85257604e86db133123667738b368f7f146428d84df11b1199e30989888a2b184c6d243b188522232010c97100820c64420952912f2145433381f10042108c030872f084657ac63f87bf18750086020897112f2199c0f88515063254a4420802107621cbe3b3850f01d210b424f84f10d9a136414d84452c4a17de2bd85f70c7d0ec63978edf0d161fac6ba884f07611cbe3d88c3f2c9e321a010c4dd0041199e20a804112e225e40f8810509ba199c6d38c4f10ce184c13f807712ba1fba333c04112e225e40f884dd09f6146445487eb1dbe1374082884109f6146445487eb1866229c94a9589189114564bc897100820414420851512f61cbc21180610cce57ac6404667abd61f2463e451589ba07c428a84231a7e368c3338da6926f22a449b472f89ba1cbc16d898b131a35cc03b82fb2c79262e26e84fb14fe1462397c021190a) (q (ReplayFast.packedGroup 6 0x87e15e94668013087c00446cb8caa38ba134c913104e244441d82688d7b13a4224426b85d609aa349c20d1d7919ee03b950b1dbd19861fb8ede8cbf139430980771dbe49bc1f2461d8442096a304c4e52c1917e633e83df259917de27282d08747484492283a3208105fe2b18cc5006205fa2f6c043208a05d492945998792167c1e044dd861618221f0c5010a890a9e05582648543137477341e989661f3a0dfc0b9016a2d220cdc4df2b9505ae16c85990e5219e4423411d8dc220d200cc00f003200846ed811d07c2363a08ec021001e00646ed811d0912138408285ec823b0064007802103d204740b58b7901d20bbc3b3830f1bb613841f188a90fd63b9c68e828d044206fc79c416b9bb613841f18a8711520a9c3f58ee701e6257468e411d8042003c00c8ddb1bde137c1f688a90fd64a8447d94f31dce1ab404e89991a3900660f4819b0032003c01085f901f6355c1508d3881f7122427d83070dfa05ac2598e3c8033187408e819b01f61d9c0f4800f003203a418b85f70c770bcc1108f39052206fa2fbc00f09c20fb445388a911664a543f587cd0bee56d418094691a31006631d8169013a138403883ed00322d5231dc4e100e22d542e28b36823b066c07d81e9001e008428887ad115e13841f6811d25ea17da30ec19b03d2003c01085f99baa3614150c4e1076506feabc86db0bf209540df92aa83df13c436d957e8337041407d81e9001e066c0f784e100e20fb445392950a8607e459241ef96e606e627080708337003c27d802109c22dbc0dc95cf1bad03ee2708021001e07a40f7861d07da229c94a8e9111661f3445484890c76066c07d8d39050a355a0cdc3271b1903ee95087eb01d203ec2a185c3050a17dc6568c430442066c1788003054103ee07d8d888c7704140f7461d9baa3764082861c8c5702d4163461d850a3612304c655294507be27081e9001e07bc03883ed16e62ddc45388a9252a1fac9508e910a8623644508b49164a2c3c0fc82f10b4624ba0f7c4e109f6003c0108dd916de375417588991b0a06e46eb81ef03f63b9ca798d15013a036c2e3829701a215e619e912283f713ec3f487eb0fe64a544548909296a565428c41ef85d6385c02a86550f4207bc664416b9d2202e40b5411d823a12241f688dd11661bac3e695b51a35047668a8dd705b204720f4c4e10042003c0f481fb0ece0b7444c857909120fb445488b30fd64bcc3e6928b1dce389404e812f16f234746ad82f32af2583c36d82211e721804634953b04b515e66ed83010f9214c46eb8d150f2222ba28dc4890fad07ee16e860914e6376c6ec84fb06021f2413d81fb1aa62544368956102ca21342b285f1252a588437a86fb0d7907ee3e48dd704f6345436a830111322dbc0998c5f0b5a4a54b1086e112fe120c2498693008d07a6270861d03d207ec00783ed11521fac2bc8791115e146a2bcc1e907da22a495087eb114e4a54459861d091207ec007862b0456041450d8d8f1b1a3a4417594f31c6a546c47d8d39013e15943568133188606b430585790aa31d8c185961310921bcc37c85508c5707a41f688a90fd607ec007851a8c3b003c0fd861d03d1188645786952af118761f688a7252a04146c78d8b295215e60fe8cac8a3704142fb41fb83d2003c28d84e103f61e441f688a711524a743f58ee7115e15e20fdc4e107da229c454929d252a1fac773857903f62d545bc8b7705da168c7488b488b470a4436541fb87da229c94e834d0a3a363c0fd8cd28af323641a68d1c8a3713840f4800f041e363c038892e83d30084007820f1b0906e6186849529ba3a7471e81b91aa607a468a44dd81461fb220fc61905d2098a099c2f101d20c5c1488221290e55f412a86d3026609040ad841e87db13dc1f644b985e23ce2211c2fd2cb1105618188108717070cabc42a1a5421faca29427f810e57c20bcc3dd2cb1003e1c5800f004205e413f82dd05420f8c45488b30fd61f34712894685431e7caf58c7284ff0e2c007802102f209fc26e84f70912145c45487eb063a14444b0928b013a0a84abc88af02d21a543d642a1801e137427b84890a2e22a43f5838b1dbe4a84643880719020a840fe8c24854313dc24486d90a2d09fe639872f054213e476f87eb1152137413f85171bfa125445787911c010a8626e95c11a4505e626e8179054213dc24482dd26c207c4b2442a189ba0a846b282dd1c4a213c42a87eb10ee21ec945809d084610547014423ac1e37f42118ead0a36120c25c441585ba389442792a109ba201c1048dfc85430a8427b84890a2e22a43f588bf05f6253a150c79f0af105e62d1861d02f207c466e417991322e0c16e82fd0542380c0e78e0102f2108cb078dfc839f088418b80e90ef6067417886d3039d0a8620a82fd05ba088417881791c020a4474a82a08b47168c30ec4dd0c1313dc2448a6a8b4713746918ee70fd624da2bcc5311a45154610f874487170e2c00744a1852255fa1c5c4fb07161f1220fc7211e110f4e14888e68717215443d888484cf0b640919583056608d20b4c6cf02d105ae37e948e81af32849ae8b26801f003c010851101ae05aca6d8d991b4e04341f18489084609fc45388a911562af4627883725421f9c684852f1b5a0e2c6a280b90c3a07c43678d4505e232e4181820117ba050c9a5826701c6) (ReplayFast.packedGroup 6 0x234ca4e81b300e601bc00e801b1dd64b9433e821d0436244c1fd8563104e17cc0a4411d898618046d08cb10616064c17980e90ece088418b86150d9e0a44a9e811d103504060cb8105020108e62de88ee845f1b340c3c49f085a0a6a080c0531a02061c080865f1b0e07d45eb8123294e010c20d8d7b0d9a06ae255848a8203061c0298d0105c2065c65881931066361c27981ab1a7a08541818239105e243c12786ad1b421d8c32a880502a636443f4810109621e3c24f842d0dc20a6cae941ab830e192c02981871b4232c4329866b042220cc6c395b723b6106c6bd418780a634046ce8187054a2f5c09185bd103e361ca5381aa830f07d4177829f00a634046ce82e1032e32c46d087ad0caa19ac282801d030e21048c78d91045e123c2ea42ef83ea0bba0f4c2a103d21f8a177c053196236843d6959684df139463041aba132010c8ab840307fe17ac8ad9151279e0ee41f84197832e2c4c0298c4703f231ec09e8c1c832f04340fc81ab021a2ca413781970f2a352c279883316e1065e13781ab17162ca40868b870416065a08ec763252a208c0a9811d0f11065e32a8afb05de065c5a542ef84420a340f7426f83562e2c5948655021a20cc5b884f316760bbc1058afb293e048c19e866b231d06ae08681f9021a573c0d5826f0df211f43fe8915290252dc67041ab821a06ac10cc221043106ae08681f903550a0676f8bee8357043413782ef035613cc140877f0416490437a866b0ca61d24091918e85030cf4086426f8e72339211dc0b5280508de40c817a846b0d746bd4219851a082c0f7414180a6050210bc0b5091e0a820d5c6510ffd050632f8d868127024c6c340538c76014c6ee8c75028206ac5c280e91ace3824279831d042e34941799283109a4a544578e910f5a37c4287826e842f05ac6b341ab80a605046b38c750ace38220a0c0531c120c040a0863b1bba13cc63a85e9108237c47468e0503ea552442792f310621b342508c010a0a31d416d876d1a4a2e94051823504ce08ec10c85650d722384ab088cd0cb2186a0b5c2fb05b605aa0a0c0530281055628286630ec64a5441194f502a505067048cdf08ce31d2029c6f305ba18ec18e85e901d2014c0a0840f09e606ac17981550363143c457826f0f59055627995ad2a921cbc42887e7063a130c3008701028e02e445786db0f5a05540fa855282ab3c6404e8154835756b4aa4884f0e5e08e4393415581c6120c245414180a60b7431d815509e63ee418e81412a92130c42688530c02208c46b8721115e1eb49488d6d0cae19fc42f841b180e56dc6e341559aaa332c6f1861f109a1fca0a0cfb90f9e213c39380a30a6206ac25882150f3d022636d955880a717a431d840f09e6014c18b80e9063a022417982210986504408bc63302aa1852044c2dd0bd218ec2078053108203e404481f5064e1c9c051884f10621b3408b82ad0602576c11a41178e4e028c42787eb1dce12dc42887e710821c040d582b30426076c3a5831702063a4c60382370c0212f2044c701022e3a345618088822f4a44705408981121c9a029c5e90c76103c279831701d20b7418e87670e420bf4aa4884f25e6210402982f30442130c30088af0db61eb4148953c80a717a431d840f0e4e1c8417e954910a21f9c427884d10464a540c9866b062e0b740518531036206ac258806f00e6084c08b82170a8a37dc32b87c103ae0214398880f0282097c18e80530d9a0a043a5c0ab13c2120c246848b1b8d0a06140864b852a0842029c31d0f5a1efc8fe848f054a06344f0816d00a649d22e4c3cf0b32022a207c2dd081d128611084a0881f4a446f14239814608540d5416b8146596410a880682ab0a440aa4089864e21443f3884f1062213443e95c1096e12c425a81cd00e601bc05181cb091e278407380ab016e02bc3a587770efa1f443f0808902d60ab411c82350c96048c207841b00cd05ae193884f062a0c740d582b3042605ac370918282d70c9c42887c7109a21f4427816b0b92192c20748078356213a3ffcb710e72332a37ac6f51675154ead68c071b8e106c2df855289870bccb1284c28fe70c849b987ed860233923e7d5ad2a911efe705946119c11e861f883f306d20f4401141558d9e08840ad81548f3f35b42a28ca283631facb2180ef096e06c23bdc6d7108506ae41887eb01e603bc11a8239096e06bc0d588468e931ce45d9472fa52235b2393c2db252234aa390c2db25223392380d2911bed1be639c8ca28deb1ce464846d38c66165231dc6f518ea0b6c76f87eb109e18ec7128d668c771bd436983d70df2382418080e90ece0c5c2c8863b1a491be663a884b17091bd633386f38a1a31ea369c6d30cce3824208c4e508211b4e18e87ad18f60c042728531115e30aa306c2dd272515ae16c856a8bab1baca1894a88ad74c9c369447585be15121f2c12322ad0aa62de860d04d3100c33e419784d250aa0a3c3012bb105163bc953682031754b2a40938a9a32c2019c657082e0f3430784e30ec2141c184847524ee21fc44182a9032e066443b92a111121ffc41583e528e654e408081d9006615ac34f8093028a051c3a046e7882e51ca328c65f0a9a3072325c6510c96034a2fcc5bd0bf11b6612c877928291b4ea7b832305fa2ca2368c72d08ae1c9a08ac115022e054a15ec6531c5d)))) (q (q (ReplayFast.packedGroup 6 0x9e4036840b1b0d09e600e82791b3d01b617284e30eea24243e687f31962366c6d0806d2919088e00e90b504f2088c205c40f1bb909e600e8e0d0a1a381a111c4e32b8104e60e7801d03521904ab8827903f204e41118d291a2e32446928d2b05d213744584223803a06a4ab8864102460cf48c6413982da04e49d79517044509e600e81a92ae219040b687ab23ee0a7413c918d024634a468b8d011a5630bc1fdc4e32c5509e60b690e11f6e443c938905d01b205cc8a282792381088e0b68fb7105a49b482c81732379073e104820f041a07f40e7801d180a2e8c5eb8bef0aae2eca0e7c20f041200740e78c791856311c13d8c7a839f07f41078209003a073c0fe820f0412007411182e102461fcc42792f325420feca9680771bc209ec6f143fb99c622c46654223988e048c62382231b0d09be160826e87eb3074a078c7a87430ae49aa4395a3d645640b8919885df456480f817523d50b0616083a107450b061cd83a7075240ba14fcd290c1e3492140d041232e0e5481a426fac8e40fa116d1eb23b20eac80f40cf80b6033a111ccb11b3e064c49841cf9a5230ac68b8c910aae34020a0cfd707fe3fe2036cd87082e366a00ac3ff22a1002e00a800a803b0074102801d00da38c4463820910c5024e8f190fd01be4082036c01d03e208b40828093115e0074049822d04de55e427886cf039e0bd40de81c3053e050412d82590582088c3a7874d089258a422584c700da45cc081802300b60f1a0a0c09d028232c466585f719c9050600e822d012609bc0e783f5013a0bbcabc8601003a024c71c81411b0e36846cd850505010506941884d109e4a543f583fb0a0a3a440a043fb87b6378a1fac50f0ac10bbe69e8d550bee35b214fc4f10d9e029c29b825b04b20034160874f121a040a140c4171e0909be04988af003a08243d6422d803a0814086421585ba1512049c01d040a024a005c00b015105067758df0812700740f8801d041205040498d3d1b0e08b46588da11a0208546cd86552742364427280a305c6007407987e9253a11f45ac8893094a189a116c093028232c46c38d3d1b3613946ce8d0101460b8c07987e9252a50ac6d04141812600740a08d17041233d47dc82dd063e213c3f583db013a08b429b8d2b028e347a116cc9119ea349416e8fb9063e213494a8d27285634aa0a0c01d0412024c7dc8141053e0a02049c01d041209bc04982ef1b3632c46808d8716b21394051865506161d8cb2a87e9252a21f428283cd082e102c3c7888d08b208b2177c26f06021434140429f85b24a42140cddd0b223492137cda10283378c695814119c908b64208d90812708b40498d9a845b0bfc137822d0b223242137c0f91a2e15ac665422d845a1534692422d81f215aa0a0c2fd0b21007600e8141045a098e3169578849f0fd42ca422d803a083c0a082f3003a08b43c885ee845b08b4623824f18f631dcab68c38849f08b46238c7718f6093c746884118d5093e1168b13045a007463d813d03fa3072116c01d045a1e440a082f30bdd08b600e820f045a36846c38d9d049e34f418386ed0f163b7a127c10d108208b400e8d871b4236446ce8edf0fd24a54a54826e845b08b4180801d08ce07f4131422d803a08b417e824e84df07f46584263abd6332a127c1fd19c908b6af58de284374aa442f41b19d760fc20a4c149176505ae17382628293100cb324141803a083c0a0801d0292311c6158c3905f606c448d966b18d631ec63086fd017205aa0d8cc4718720bec6158c7718f656d4376884d0ba214c20a4c141003a05246808cf505f609bc6808cf51a4e55b4695416b89ca11ca0a4c149028200740fe8d3d042a00746588193060608b4091820d17ad05260868141003a0524b35816b2b5a06c20a4c16b1ad2028c0a483191ada56b40d88a0d2b6a3574428814f2a521f9c6a480ab092e038a0a4c2e1029235b20d8d5eb1aa905262c48ca282830074107801d03fa05246808c4702822f5c0918cb103260b8400e867b1b0e59ac0a48c47196200746ce810d1b4221040d84149803a05241278c1d18f60c2c10d424f8292050400e824f1a560c04137d5eb2cd6345a127c24f2cb224643f6424f803a59ac427883125e61fac00e82812cc2180410ec0a304cd086e61585312cd609ba0a4c149021a05041528317003a301c6728c7b1a56048c17e80a32bd6378ca53862d097a0fc48768645020507a60438bb2836334041858d910a021bac24786630f1e243c48887eb25de3b7c77384531b0e0dbc31693831af5065e05181e901c505260868317003a0c040a48c772bd6377c31684bd266a0fc41e883690307060c081414986020b74191884d252a0524a078c1c82930c04191884d252a519c0868467108233520a0c20d0039014e18594c8803b014c00e8d9b18ea38240828b8504a607e466f411d851a08842b985e529f216742a5401d80a6065c00e8105188d00760cb81050039045e329865719c904066728d6d0286301a00ec10105e6065c0748053003a045c0a084f3036236842798653098618041738d9103ea34f4aad891311ae244441d890f25e602e45eb959f28920acca504117832e0074029810105e61d9c79c81a30cbe361c279811709850076029819702020b9c6d08cb103260c2c32a88331b0e13cc26186010a0a047469e81551036) (q (ReplayFast.packedGroup 6 0x313c0d7822f8d26010a0a9c657068e4b3448e8c4e81eb0bc42d1401786161d8c0c982e709c23944a36961300aa229c45488b30cb61bf430b81530fd60ca42a8808f01e5001e00b800709c203d43fa8c9281eb005c00384e1045e03d464a422f802e001c00c8c992cd6325c11784a50fad08be27782cd0c5e22a4645849308e504fe24386eb0f0d005e16e84e1002e0064003813f05ba138417e84f908be2aa4691413f800e04fc11782dd07f634ca117c50f0ece03a499483cf09e608bc42b413f800e1384277842d08be34cc44a842d1a6634d467c849f04d612ea003c13f000d066e17983f4827f138407ac4f914f1001e00c80f50816001a062c09d0d5a18041f993830dfd001e27084d509b60c7428886d50cd60f8c11082910266001c241847311521fac950928b013a05a4a4382590f560aec062819b0c0255dca2c8367086e3af40ad813f0ea903162708cf1076633a2003c6d507c604cc148822101d203143b382f32af208cc0b481ef1e720954312815902b60b0c0038758818b1b5406283e3881e4a2c04e8f19090211cc1f184931979135626a8cef19b212de27d8301096d135615684d5018b129423988a911664a843e680bf0daa04cc277831709ba066c30084bd0f42031408144dd99e2260c61144d5ac920ab416e84d5094b120c244849319b60b4c65e40a5a71e029404c93c4881703d420584a509c2163426dccef0766339a252c2dd2c92129426ad34f08e51296207928b013a0b64ab388da881f13843f5884f11524a349418ca4881703d4205858d19de04bc46d862f029e33b2205c0f50a1e03a42408473081e027420584e1090213e428c8419081e120cb2482dd0646213c95084a519da135466144a5813a0b62240d64905ba4d3a239c4e11491102e3b3840a881f592436f40f5881e03d2205c4f30815103e16e840e802f0bf400b440f89f20bf4240440b8db655e421683eb26010e2620c9196817f02fc9c740f581ea102c1c4831d0a22103c3d68e310031103e4368018881708241c4c45f081e006416e84e105fa0c74288838912321b7c42a809d115e21ec3d683e30a6e102a207c263003103d600c845f081e0bf418e851108e608243d5866b10b203d42528e0109f212de244892c894b0b7427082fd26b21b7c42a809d10f60f8c20540f585ba138431784a11ba2106407a419d833a4be2250c50f0daa127c42b842d0c921c1c3a980c7263a11da239c2dd09c2385422985da88bf0b741fd445989561352229c4930912374c3248e02871313e41c48c80881f0b7400c840f09f20bf41fd8c850daa138436f9361013a3c64b1743fb8cc60fea207c91910aa21ec17e84e107c6119c2078e011c2a13e4317962d26c1103e48c885510f60f8c17e86df09c2027416c840b85fa1b5478c84f91b7e124c9b043fb89f655821fac6db115e54d43d64389883a117a170c7052b350b6636a954e855b1e4414fc4f31a9508d63248c9c83d313bc16641dd861251920a4c2e109ca19ec159953080db00740a4820503f2082c107806d1a5234946158c9117862174695406d829204140a4806d041e082c0fc8205003a545c0ee8c1d162604f463d41dd83ba338c5c482531c19077645088fd252a0a7ca84823503ba07a457d429f9652522c6724279914223f4411858483bb139c30881932772077441242358246028c41c4231855a54c2036c149041e07e45c28cdf010e01b20d8c173212d01b60a482050416083c5d2806d066e529c84c4149836201b411881f10292368400e87ab1962367c6cd86570cd6503c48792a12a36180492e83f1083608d2118c1b10292366c6808c47003a53c46cf422385ca1d84ae241dd85ca1d84950838883ab12ac0d3c35d034e4d7a0d8c01d036234a403681d509ce07c464882fd04022f0c0a48d2526b20dcc429860111ae0fc41ae84db1a19075600e81b11a520524692873b1855073e17f9359109a213c94e80ff00f603f20d9c2ff0bc506c600e81492bae381c00e82d9252238320d3c3cf07e2558c24541838c024cd2026c50701fa03fc03e804d0681052600e820903fa05246808d2b185e060c64841498292082462381fd1962368400e8d9f0ec60c2ca07890f252a08c20a4c1fd0412007406a8149183a060c63d4149803a082406a81fd0292383467181838e4a1fca0a4c149041a060c13d8c068307007410480d503fa01b409187f3109a213c94a882325e606c417e8193036618040d3940f07e212f40fe820d266a0da41e881d502020c5c0c141b183fa09ec672414982922d646d08209188e07f41298cb08293007410480d503fa1fcc426929502923834a078ce2829307f400e820901aa1fcc426929507ea07f400e820901aa1fcc426929502920f54a078b8a829307f400e820901aa1fcc427884d00da339459481cf0c0206c494a94b503fa08340a481dc839f4a84a8d413987e24cd41b3828680db00740e7813900da08140fc820b174630145e18bef1766300460382e12bce14240828afa80db073c00e8279003a073c09c806d03e207d4ab88ba3180a2f5c5f78c0705c20fea09cc1cf003a04e4111820503f231e46158c61183a31d463d82e52bce14240828b128447073c00e822304f334a468b8d011a560b7c271829f2c55088e0e78139003a01b40f8957118f2318463d8c4705ca0fea036c1cf0446) (ReplayFast.packedGroup 6 0x4c1a103d24f21b60c6408184bd080617d493540c7834e5802060c22b002e07c40cd80210a2212bc1ae84ef0456005c06080c700b60d749af83f1260e0f3c29e863c818f0c646f981028183066c0108511095e0d749af83f1079e1edc31e853d0ae20cb2010c22b002e0c64074850f004254a406380c10342055c099822b002e00840f8847103ea081c000932909de1e840538369079e558c980420786c20fc4aaa83c283ff436c91b83ff249d066e0cd801883a3100c1ff926b0b4a48da099c42d261104262a0853d0e35005e08480d7043204cc00380d702120d1c00b820f044200640e8829709120bb427083ed04fe0dc200bc0190266001c06b8109068e074414b848905da0f140ff8207056a2c2400b8b50856b137c1f6887b11521d8418180fb1636064c1748e9504260ad20ffc3c509be0fb445492a1114e20dc24482ed057e237c5a880b90b862c6c74a81ff0426105458143c5969e03ec5cb43478432083c00c84510a220f1427083ed07f60d1a1e2c33d115d0afe5a680fb17210ab619b857884ff3a54454421989c21472084c133041e001c06b813302120ab400c82bf04fe120c10c8dfb09260b4c6dc427f89c209fa15fc1d109c20c2410c93db0d210ab600c8b7d055a081458842ad855a0afc5c042ad83a2200c27088df170504260998109041e035c1e28205010e008418484fd01fe1ff448a83cb07ea125424982ad0c92114ca5b8dca855b0ab464143f580420744044813d2c590f2e18484e129a10f1601084ef085a021c26f830909fa03fca6887f7090609aa156c7391c1d08be33186571721042609980d7000e08bc107802103a20f1427083cb02120ab401043cb80420f2c3248954879713bc1668944878b13840108371092619245b5422f8266035c003820f045e0f141028b14878b0f14117802109c20d1c317894d083a237c58d8b950402144c5814347972612541b8422f878a00841178b8d171e18bc5b3849509c213e420c886b172108be270802105ce06a41a38657083a4a345c988a9115a1fac95088d701e61a0404e85bb2ace08ba1e2c3c5171a103c5c843c580420224abc894d0c020fd21b8cb8f11be2e5a1a5c13d1b550ab6270842d093e13bc1358b91121e503a11ac13d1b4d08be58688a116d50866270879883ef184417486ca8067021c0194169883a10645b34153acce006206bc15301ae05a41078c9282d3035c0038b1d09a232620a9c00701ae2c7444c8c8881af001c0a98133041e00640e880d702d21294249801903a20864156849300320a5c176822f046a088474a81f6855b18bc663422f8d7607a43fb41698432137c27e851702d222a417685a282d308140b4421999d2134467840d7966200640e88b2f09be2cac17684ef251a13ec45388a9253a168c16680d701f62c7a0b4c4df09fa59ec28b8c15194a458c454415986ba4e0cad9886082a704cc10780070266054c5968ce709c224e20a9c019092a056427e821902d20c3c110828d040a054c67884e121124fda10cc205043205a624a84e12cf6329475a8ca882a71974454849509be59ec17685df02a505665958159165e0d1c1028b0482b3138424a8b3109f6537428b8b1f11521fac1ac86db160a266417383c482a7329c60a898b194904ce00393d8801f0bcc3c04007800e054c0ac800f020a3222007c133020a003a099c1050a2232cc156816919721eac36a834b182e04cc64d822f01f632ba1a5c347196d05a62708cb310da305c65c82e70ca610749468e431152326c3f583c502d10ab6659851103361ebc65c866b2689066e288819a83a313cc4c6400f801e32b20acc10502a6001c6448019069632bc65c851101f6326c0ac8cb7055a066a0acc4e1195e0fb445492a10442144447d951b0d5a180427780bf018a1e84148813302b207421a5c371069632da1b8c4e119720ab465a849529ba247a1a5c50f08a2138465c84fb0ec626bc07482eb0c5e000465593290832124c1e585192cee01549f788a71152159434f929510fa1fac38894f3013e08243b28c170c161d120a9c10502a6001c684834b1a06150c1b88914869704140a980071a1200641a5830b09c2198c4958d0528da122467f888f1a0e503c0f4890e8697054c0038d0900320d2c682840f8616198c270892a86970c2ca078663121e1fac950966b184e30bc68384df06961dd4356860128da53cc241809d2889102e185896487f7031445443f5883a195c70e40c589de1fac95094f311f60314a8d43e381721bc423142c382221ef2117c50f01d212843b583cf2651054e003815309c200641178105055a0b0c185866328da3bf42448493083a364c3248d7c858713ccb128601055a369c32b841d2ce108be00c8511020a066a0a9c00709c200640a98105045e0c2c331940f28da243c241848909260b0c6c086491b2d0b0e27782d3059a35e2117cdad0daa0b0c1f18209045d0f8e241849305a6360a117cc4f05d613e4270851711521fac9508e3529e61dd422c809d0c0206bc6c19577083208ba161c5110f5619ac6d386570849074695087eb05d653cc3ba809d0c0207420a9c01909c204140a9830b0cc624aca368da90906124c1698d7e82a7041400c84f909c236b46d5889705d6145c45488ad0fd64a8446b8e3529e61dd43b9809d0c021ab4abb835d1b0610640a98da70412))) (q (ReplayFast.packedGroup 6 0x32467785170e1618d20bcc6531965054e657812f8602190a038c071002e05f4003407180e2035e082801680e3005c003807109be04bc38184df003213e46cc84350c5e1fac164963280e3005c0828070817f4a347094071802e001c03884a1084501c600c8017000e36b427084350fd613e44548e9d251a36acb358da6802f006405f801701ae2cc427d84e1086a3a743f58b2d109e22a40bc85171642120c4ab95cf05a62cba00bc0bf002e006412b815309be0e240388b390c5e0b92038c0710912237c59e415384ae13ec05f801700320e245a084e102a62ccc3e482dd167e1514b358b3c82a7054cae78b3d08162cfa1c4c25702fb05f421a42e587122cd212bc0bf002e00645a184f904ae2e5c26f801f086a2e0c3f5862f1152255428b4257817e13e400b8b4309c2130c74e84ae817f02fc12b80d709fa13841e58434817f095c06b8019078a33c426f82e50982028c66e80bf0c5e25621e2c25701ae138444c843519721fac0a988a9251a33aa12bc13d078a137c00b801908b601c41fb8d230c5e095c689445b878a137c00b83f70f3234c21e2c13d002e116c1e28d3507ef0fdc21a43c580e2138418484fd002e0064b3384cd1236053c1e2962d1259116e270845b0f32384a22dc4e10612226422d95cf010e1e644b594d0899b138469185311d3a3664ae78e008987005c5a18b6107ba14c2260c01f01ad12ee06b8e9d196912beae78b948477195411d44a5a51a3692250c6c7109d0fee17f83fa890f07f46fd445da1a6424c22e90be88bf0d8c1e44111822236ac3788d4483734d7c1ae84ab079e0614260412f803e001a038c01f08be04bc00681b900e2083c6844071803e117c26f800d00e2083c59941b9891213dc26f8517114e4a7400696350fae2d0a097c01f08be00340978153168206e469a412f803e117c006812f166606e4684412f803e117c0068489113204bc5a1445f803e07f4003422f845e117c5954481883a1202242cb2b165e2b245924481883235f2127c24f1a05116e65c87991b4d10ae0438cb8880b1014041807d111a1ddc22d86a30855086637e8218818f00ac06343e3891e0f8a239c4ef0f41075e17e81d6823b0bb408e411188a20442231d66b08c5094612881368583120c160447180061e8a1f6c2ff07d9005e115801686ab05b41aa446389521ad2095c56d0255117e117893488a7048c8af40bf89fa02fc28b4437824645f2212c6190a29103e29d8e2487f70bf459743f58c2237ba1f6c30d061232e21d8c3b104d50f2e3f487eb068e58ca1e2ccb904ae360a1c4c30b12bd0d1e94e929509990b2620c8d82857f02ac22042b59da232ca14fcdcd04db04f466042578612021c20c8886849f3ad468442438ca619fa119c5af0d3108661368e90840f194c02b41ff84ae168a0e8cb4f172e3a445c041a18f6231a20cdc85b0eb105864338d8e82bb057c438414d879e216a09ac1af02ed003600685110269051694f8e28827710ec1f84135826a0432063c04902de3e6c0a640398072031a09ac22b03f2005a07dc53d0a7e1b4a053d559049a559a006c22b002e07c400640218956555a006c00d045607f400b400d803208ac00b831900421b541e580a7052200340fa810509f204ec24581350e9a507c07d81f50336436c15f893c81f7057407d8485068d04d605381610456005c01083cb0daa0a4409d848b0a2204143d58753288e07d409a814482c308ac00b831900421b541e580a7052204ec24580a5001a07d4082871d05e622bcabc82330c4a1cdc75b86c900a2066c0fa81a1004605847fe815d0832010c81f924b20fa49342b680271101066e2498489078a36fa0a2c15d068e12141c4413b8456005c01083cb09f20a440fa810509061d3c3a884ab053e03ec09ac1f5026a090a07dc4e102ba145c07d8346817f561c45440a78456005c01086d5014e07d41e581050632144405f813b056a074424588c5263e544c12787aa82771b543ae87ab03fe55e205fc22b002e0c6401086d50796029c00681f5095604ec15a941f03a20964a89843d07e1029e05f8369014e218209dc22b002e0c6401086d5079600340fa84ef020a14440a287ab04321d54084813b04b24bb421e81eb0b561c6c3db83f0828b08ac00b831900421b541e5800d095607d4277851105e622bcabc82330c4a0514aa182071d6e0b24112843d00a20fb40cd930d0b4a07aa1f6d00b02c2180a0cdc19b02b900362778369014e0034ab9844c878b35e46dc81db18a50d1e5ea8bff092604ba0aec34717c102fe11080bf02ba180a10cc21907890f2e24f813302ad0f16971875486e30e4c91840fb91661f341938bc901f62f721a3cbcb01f62faa196c4bf28ed0afe22781e5246e1024935424380d6113c121413583e23af409a8eb707e1090e03581e504863fac81e840920bd090e121923f21be102493a424382ea429c8b58409231d04d60f8831901d208f41218ebd026a504431e83f082af0c640d08156856b0b2415d827f8ae64aea10cc59b0d0a4c7c97186650eae0ef49424207820a1eac36784c3296209620ffc6cf05e605143ac82c9044a1a1c38d85ab03d507462e9931f0b4207aa0cdc41910d1031e40090ca81830b9c27080f280430414115801703fa00640cd80210456005c0f880c10a221ebc06390db249e07fc103805b03a2) (q (ReplayFast.packedGroup 6 0x27c0be45d1a546546a29ec53d2aa50fd67f8911f01be439a0d0c1a10ba2184c1fa45d1913637a22e6c949161e18445bb4191930a2dca0b5c19102d5172e30886e28b8b092c9d245c3a3a60ffc8ef45ab897612944a884c0839f140c0e745a38816050c28d45859da21062261c39f0b09057618a870f02b9066e261819b020e2cf20cdc19b0216130a003c007267d16560039516822f001c08b4101800e0402036c00700d90076003801c8afb001c2be4585800e17322bcc00716f515ce00395708ad7001cad64567800e54222b0c0071f71155e00389968aa7001c60e4551800e2ca22a1c00719c515060038e068a7f001c6f0453b800e328a29bc0071aa914760038d488a37001c69e4519800e35aa28bc0071ad914560038c6a8a27001c6db4511800e364227fc0071be113f60038df489f7001c6fb44f9800e2d9227bc00716b113ce0038b8489c3001c51444df800e367a26ec0071b0d136e0038d7a89ab001c6cd44d1800e3672266c0071855130e0038d248983001c61c44bb800e31e225bc007162512be0038c60894b001c62344a1800e31d224ac00718ed124e0038bf88913001c5d94481800e2e8a239c00715f511960038bd688c3001c602445b800e301a222c00717dd10d60038c008867001c5f14427800e332a20ec00719a910660038cde8817001c6584405800e33821fcc0071bb90fde0038d6687a7001c70243cb800e2e221e2c0071b890ece0038da08747001c7044389800e378a1c1c0071c190dae0038e0a8633001c67242e5800e31ea164c0071b810b060038dc6854f001c52a4285800e370a137c0071a19095e0038cbe849f001c62a41fb861a1424188890f0fee3a5c07e86e1054d066e0038d031a4a0b749c994f71a422134285849b085a3ac4698418788660ce20bcc7970a5103de0038d9f0026093c24d8d96812b4ffc07b403da24e598c898401382f236040098d9706de061c5af80951b4a106c01e80b5031f48a4198912e812b001c0c38b5f1b3e36b418680131b2e13fc0bc8d8106de391401e80b50ff24bbc230886508ca12cc6d486e10dfa59d43ce8d4307a6341a01ec1791b02120c2468d970027001c6cf857f002610b428581791b02066c23d818f24fa0152009c0071b3e041c27481791b02004c24b8da9093236942168b5f0a1615fc6d6826f0ca622f423d4013800e10b46cf810716be142c0bc8d810afe00040fd803d00260dac1428257033611ec0c78095262611cc40683ea8337001c6cf810716be36b40cd826e84af001c6cf850b04ae222a142c0071b3e142c2a78547079e04e49948f7d0836188c6d2425786860dec6d68da92902350a009c0071b3e13a40bc8d810a7a14fc1b385751b1a104c7be919709b2004c98941fb800e367c0838b5f0afe4a9c12b80a31a0e1b540fd87a684af001c6cf8179020e2d7c6c09103083607ec6d24179800e095c0558d9f020e2d7c0bc8da5058e36b212bc0071b3e095c0838b5f0a1615fc0bc890104df36946d687a70ca61c2ca0180b31a85095e6cb824f9b5a061c5af80b502f20b1c6d24179800e367c0bc81fb9b5a066e09e81fd196d061e00381071b3d05e60838b5e82d313b43c9852882a71da43b58050829f0e0cac79440827f15345804131800e172c213412f909a065208fc4f52bcd035ea61957a81831b348c58eaa817f105c34140718c262d5202ac26f058201541d1839f243501561d596108083001c6018c070dda2f3a00fc0070d7d0066308860f188500363318178800f003403880bf020a035c02080bf09c2006400f80071a060fe42778d2d0a36348442082cd19ee213c941400781ae010405f800700aa210414284e1003e33cc20e88fe80ab138400f80c0800f035c02082eb000e122402a861103e2047a020c0bf020a035c00380bf0632006400f80411a0634bc3e484f31a5a1b340978d21030e54a2097c01f0082035c25b8d028083035c270801f00820ecc683404181ae02fc270801f0082210420e86530766390c679404181ae138400f8041091203061d98cfe8083035c27d8007003207c408f84e1003e145c45488ad11661fac43987cd018202744c18cff083a194c09f8d050d9a3c640fa8cfb177a0dbc020411f89c2007c1d98c2681af02fc00f80d7020a342206bc4e1003e1fd469840bf82a6007c05f84e101ae2cf41d98b3281af138400f8899049d02fe68488991685007e00381fd003e138400c814f0906001c2448493086a028c3f593df11521ab427782d3017e10b42248445007a055c27c851902d20f2c9468dcc817f10d417184e11b7e36e413d81fb1af204145b1401f803e001c0fe84350fd6213c27088a9017e56d400381f90949007e00381f9023e13842e280070032138408f84fb029e04bc0fe86cd003e10d424987eb1152146406b9559090104be2708435092a04bc3f581311b45047e0a7801909c2122424995c1112e360c08f8d9882fb4a5494e8763061a5494abd94b51d2e0454202415383f2001a045c08b27c9053e270896d086904be00c8495092657b40a78d7e81af06ac6bc407183fa001a00bc4ab0335001e06b8017000e05f4097817d09f600640388017000e12ec270801f086a054c3f588a9251a146428b8cb30832120c48d8cab05a632da0bec071002e001c2608cb919ba138421a853109f21facb248e9d1152) (ReplayFast.packedGroup 6 0x430c4b9856d24790b16021922b217e024483c414182820e4c1cc90cc84e72bd45e8855d175d05061ff80430a661024929401581d650bc2f580150bda010c0a08175245610248664141a85e40d42048fe0802b03aca1785eb002a050413982759fd20ff47ef427382ea43741fe90c2828303aca1785eb07ae06a40a0802b02ea0ffc83d8f6b239e3da491d8069054a0a8c139827500f20bc416a87dd037a233c2b4923882830ffc201903a81d720f437b85a702710056a178141285e17ac00a8527214e0ffc8b54015802a03ac1ff909f01ba423a075d42f22ca03748894015a85e1f7c00a8fda80d708241008143025217ac10280eb20160a941ac87a700d50a0602191a92baa4022116c17305160e9c1c7903881d708241008143025217ac275810703e2081407584bd07e20a0417a835306b221bc293866b054a024c325805d275619d411642818c060a0415282a30f4e14a421d843d06b50a2e1d583a906e10a062f582c481d708241008143025217ac1eb810703e208140d48601038a18e4301828b05964dac2c780eb29fa10ec21e825b054a0a02145c205041218e41008143025207c408386030bd60a2c16482a305890b2611082a5058b1e9c8ef91ef0756409a145c205041218e41008143025200040e281bd0c02041c0f882d505f2185c0b28b010aba2ee2094c4a706ba17d424540eb8c5218dc1eb8209040208140d482cb058a03ac26b936b26be0cac1b4812905160a8c140428b80b60a2c1bd9446850339c472c8f2501223b1a0b9c281232e0eb41cb922a82d301fc1644143840a0434102801d041207c433585950f5643940b4817308160ffc0a1924282e708140f88209003a05a433585950f5643941ff92430286150c20c95690631050e10281f10402082400e81690cd616543d590e50802417c7e4908d00da50bc8e1814302de05cc8c78615038606ec195927909720fc41ef8536880311942448461086a116c20084748ca3120c25684a300ba038403280b51f823912325cbb50cc63032313cbe500fe180e5e88baf17d20f5457a400d8c0600346d3461d976a189c605461795e62eb409e8bdc86b70bc430e433f8c2e21a419f835a8c932d5c5ae88ef16c1191625388ec877b0ef49a44643837e02cc5b7463b85fe2bb231accf10aba2e5a0f6c2eb03d918be307899b0a5d189e1ea93590e4a2e42311c4210795187e329865719a508565f08bd117d62bd45d785030429186e7ea839320f5073e5308b691b9e36ec0e78cc28c2f21a430b839f070e40e230bd02f0726481a30ac5950cd649d2305d27924ea19e492e4603801a195c65c45f789ce38ba2fac599266e0f22045c08b00a1067e167819e884315742a143f996de2dd47468b7882d31eac2ca866b24b904be1fc812f02163622097c3f9025e0b7424d84211ba904be6f483f9020e2dcc2fa85f71bca05a46f381fb025e0d346ea45f79d1a1f143548dd48beb0fe42748301098e142c6ea80b52c6a1fdc3fc87fd25e620c441d891528ce37940978de70f260acc3ec86cd1d561acc15c8c6304c21124300819b04a602749648267199a355c7498bf0825f4a7409745e984f6066a266c19508470c44427442188424e4c5b94421820e0fe20a7c4e706021f140a8884f0d5a4a840a7875c882b2e4427987c5109e0c442548b7d1d1a2e321d8c4e70ec221341d8884e858700742a042b38f2617ba147c301298d0766426842d09363ac20ebc2e5099a09ec2524117803a075c08b81f1020a0764127c4df0976076c1c141d989ce194c17284210765075e082807f03ae19c43358671003a1eac20d925c83af076403f81f50ce200743d581d700ca417a0ecc671003a1eac03f81f103ca07d498f81d7074a3af403541d788ca143422d411188365614485928681eb0b0c0888d9880ff041c03f825701ea07c412740f58bd2007439d83c481d30c042f1407f820a00741e284e701d2147418184db00fe51f4127407f89b60074074851d003a0f1417583030642213441b8823109e195c0d482a7040210cc0a181d903ae01fc04282b306821052074c3c501d20a3c2f484e705fa4d64a3e884f01ea093a147c26f020a136c17e827081d30f1414280e904de4b2c48487cd084617a2074c0e905fa17a2074c221062e0f140748671051e17a417593730bc6213c74a82f1049d0a3e1e282eb09ce08840e5828f051a136c9b99483109e08443ed86ad0fd60bc438445e9820a136a2e3c4070a2a3a3424a44078356171c2ef86b318e20b7420381071631101e2ef86b30a0215146118301295a30f41108291062a422420345df803a12ea2e3d569035507fe1488221109a07fc42741ab8356177c58a41ab8bd231b425085030b8e312416e82ff016a06ac0cd86b318fe504c36a809d089617d40308c3a8beb08841488c8104b23af4a03813d183d171e2e3830d1901171e25081ab03361acc63f829718da02d42f4850301f2504c04e85c701a20fd22f4c4a90941177e08384a08357028c0d58c6d19020c3428485df282615bc63f45df815602cc132870b187506ae64080b50a06028c186834d2cea504c3fc84e518fe1f9c63186cd13c206ac2468c568bb713b429445d583f208142a983190baa083c20c8611003a150a2eac5d5041e10622eac205003a04142a985430aa20b9c273850911424fec37188fd00e6))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac3c1822f091e49aa00ac143020e070410281c306a6000c10481f10afe00541938921109a213c94e92a100562e4c242851f07f100ae7228716802b2d741a58cb4800b050c00186450a46041c0e0820503860d4c104820103e206a4253857f0bd60014152824b049208f4151844d09a611c413b83a5042a00542de81cf1afd005689e905701b2442a002c5eb000a0e944bb8bde800b0e9400289771aed001697481ce800700d4015814309d600140e183f3079e135c267820107e2503425e81c10376000c0ce8107041207c4102806b0a52005403c88e90fb608f4151866b04ee115404d932b00be0edc02e860b007d01e67188401118242dca1785c2808b4eac02291f10cf247b2022d3ab008a19dc8f5406b840200140e183f1028613ac1f98035040a07c4104810703760f3c03580150f4d01ae1c5940c80cf35e428180b52825018e0068092808b19d49d54035828613ac00281c3097a0fc4104820103e2041c1f984cf079e00ac01a81290bd500ee88e901901ba475201ac583281a00d42f384a90a5200ec01fc29f16cd00d6256885b0a52089436188f4805700140e183f1040250340a18107041207c4102838506b200ac01a85af0bd60cac25486170c3a044420d8fe121960e5c85f4035a81a0d6427581c307e60f3c0dd8015006a00fc1398045092e0504922403589d6149c01a80eb04e6415c9389255072619d491f828724e901166078aff17b60f545db4035a1be43541d58fea8057080400281c307e250341ac814309d60fcc1e784bd0376041c10481f1040a00d400a802b007e126c29390df0b6e17042df8da30c1a37e201fc371059100d61c284cf020e17ac2bb832b098a00fc25484772c5202740328035045e0034070848d0aa900d68269045071e40ea015c0150cd61e9c03290470806417a00ac4d70b06503401f84a92c520924120875902b60c6a002c143020e082410081f1040a06a400a833b000a00ac022803500c618745ec40638cd6018c201806b07fe0eac81d9003285e05c408c40638cd60a042f6942f045e05cc1f68650806b0f5c03385bf006a019482040358b7e19ac1c283d700d608bc33a83ed004a00040328fd51ffe414482b901d0ca201a401880630a42015403c905507d210e43ee8fef101200d2035d18520a605bc1c98119285e48ea033c66b024e185c08885b50282010c4b99080808b00ac0028143002a0cec083820903e20814022804900ce021c5b58b532ad22db2033ccab0a1a331a024ccc1010e2d9a022c4ad11c900ae0028143002a0cec104820103e20814022866b0b5e041c0338049005601ac30b861d022304c45768111160504c60938141010e015c5dd4127845e021c3298bba80d7049c035402d8bce544c01641278806230c3a687510a6901ae035804320060e4c8b4406b80d640ec822838f209a1d44810406b82de46941c991ac8057189c02e802a8093168476a85e7005b15d41f8402b805a00ac0b791a507fe46b2015c02b207500b60169168808b00542e981b8805b0ffc021402b87fe4112002c143002a041c104820103e20814002802b0b3e06e4033402b840a07c410082090286041c00a8005035201141f89423020e00b42568ed500563f847ef8fe91fba0e1c02e402d87e2508c08383c11daa0124015c02d005501267f08fe91fba3f8c1cd805c808b07c4104866b008a09d47f0404583e208241008143002a081408380050aea19ac42c833b033a13ac0d4806b026212b42e9836110b61a6c02287050e6a0d0c93d831b01a214a402f84bd004606f40e295ba808b19ac38e802b24f6059c12f9401008a431c86290c12122115c07040458cd60114871818b2129011607083fd08b900ae335839100560dfc021402b805605bc02280490fa61f4430b9321116a4da4093852b0ada0b8c051840f27f904c633586270bce01742d0824680d701ac85f83a921820ef4864406b87260e5c86583bd21a900b61c283d707e23b540168393071a42ea016d09b215242fc01690b880cf0cac79483f0800b0f5c0d4806b00863f8483290cd005605d42b1876f26d20014404828900ce0e14164839909460b141989447285e071a035c4eb07ae06a40bf942f00d609f413a82cb02620ff486e4131826205d48b041318b2e04c2165d0c32136418c0ba837a84fb09f41d58393218509f61658fde82ff05fc17c827d1fc6149c7f5427d8756435c29390de82ff06c41eb81a9026205fc7ec90ad06f641820bfc1b10e3a06a413e817e82631c7485081310cee19ac852427d87ae06a4015827d008a1f4c99088b9217a51d4200c35d0c0505fe7eb8fcf02fe3f921c8c52d21510dfe8a9909a86f7009c2b188b90ede20240029438850f4ebc41e8e1f0b4a0a1c1f941b183623f94856816f214106c60d88fd902e23f5a0d8c17503610dc617c8fe30756435a17cc3a9074e3f92139c5b904e60dfa164cfe1219a0eb486542738b7216ec0438bb6838f42ac866909321a6158c0e34141883603ae1bf8afc812308b41c8904880d71bdc2d386690bf60fca00ac3d70286041c104820103e208140d481290bd601aca1780eb002a09cc19f814105920244165cfe107223f92048c09120823f547ff838f12e641242b6843b20a902461c8804301223f4a164d0391fa23f7c0488ff882830cfc0a082c505160eac30d843b22ce) (ReplayFast.packedGroup 6 0xfe2035c3dd05ba0c7c42787eb27260bd427283db0a62027403582b3167e08e45a1406b8d6601ac457406387ba183457b84e50a622bbc3598aff1d1a2c0a015c3dd00560364075806317d903ae1ee84e50a620b742ac80eb013a18141ed40eb978e1b6c9538bfe81b30b745768af715f213942988aef26e6213c3f5809f8db6193c1ed402b87ba0bd416e802b063e213c42987eb11ae03ac04f8b37164a1accabc8b750c02052c5bc409f81b2027a088c57f16dd03ae16e80a30a620f6c2588b250a8a2de206cc4e509da0acc2bf849b085a0c9cae083dd109e214c3af87eb11ae0f6c04e84490ef21b6c06c8b43167e19542fc409f85ba1c7c593831f109e214c15987eb11ae2dfc30485f90caa2e0a015c2f505ba53dc42787eb013e0f6c04e80eb05660b74a7b884f0fd6182442988d7109a4a7417f802b01c217e2075c2f509da1d9c285857f085a4a9c3bc819f0391027e04f80638a16126c2ae8062813f33243368dda80930b7400a80050006050c08381f10092139c19395c1109e1fac95094f30a5e027449480eb166e0c449c98d148093000c0f88143020e0b741fd831f109a4a740248b771da23342024c003040a07c410082090286041c002801500920b741fd831f10a6235c42787eb109a4a5427283db0c1214c404e809f165e2d040888b8128c22e5a088c107254e1b545c986570bf1027e16e83fb063e213c3f583db013e028404e84e50a6221349c981110cda380c69a857f254e1b543d3411180f233c2024c11100922fd409f8bb88093139cae083bb1782012462d411185fa18ea00ac2090286041c0f88205002a2d6c11a8cb2802b000c104812f09ca001400a8143020e08040f88205069214c40cd88af06921394298819b0d660b74192884f0fd60f6c04e806b8db20a8c36d835a802b000c104812f000a050c08381f1040a00545ad8b8f06920b74271827103360c7c42787eb07b6012604e80ea802b081409380f7040208240f88143020e000c035812f0092149c2928015023101265ec83090afe364c72287f712d2044482390d5094e01940244127841208140f88143020e157403540eb85e2520c1b986ad0b6501ae5958cb319d20bfc16e831f2726213c1888cd6800b000c0a18107041207c410281c3000a04bc0358b2b19660bfc16e84e50a620c7c0cd9393109e335c2749579085a126c1358ce880d7000c1048005025e07040e18143020e08040f8820501d60d2409384e50a6201aa093c143040a07c41008209020e000c0e181c1000a03ac09385250a4e0d24097855d171e138c9ac83730ebe213c1ec831107622df42808b90824f0d4c0938129171d049e1a48127025e138c1a482df063e213c2748529098e09aa093c645024e10545c74127824e04a616e93930afe37ea093c4a90afe129c2f5932f109a4a74aaf83a51b7103ae090810717b22d6c18480eb06a603dc09384a90afe129c6d18d931afa391403285c1046e1fea093c12f022204663fb82b4822313a400a40eb825e13940838b5b0a4e149415a87f70fd6005477380f700d755e40cd4015a5421fac27287611c6a546c1ec831104d6364c2148503111100160e081c30006050c083820103e208140d480050a4e148400a806301d62d5450d806b01ee363c03dc655296e500c94c807b121d01ae5e981210f26013c6c585c50bfa363c2de806a81d715740758b770f26013cabc85fd11920fe2075c2fd05ba0c94427884d252a0c445b7946116f1018e6568b2505ba0c9c9c9884d199210b47588cd2802b050c0e1810703e2005403183dd07760364597855919e103661ee82dd09ca1d7c2c8832500ea213442787eb07b6027c06c80792af2326206cd579163901e6284817c80c700540a180050a4e07040e18107041208040f8820516422eb465c805d01ee1e4c0278cb50b8a16042fe85bd00f24f2c031405d89ca183c17582bc802b050c00285250a4e07040e18107041208040f88205002a017407b809b8f4e026c32a81ec8137183c5b083090a5e1b8c47e809d01464a746848e450daa54ac6cc405d809e17142fe854d00b901e68f591d707be41c2035d4b70caa2444a018817116e03740bd405d96c219543358092802b00542a6832705fa164401a8037aaf22d0a01ac0371099005600a854d05fa0eec5808b93064e16f442988d728dd005617e83bb002a2e5c16e84e50b220b442a28b41013a140436a92a7170100563368634800b07040e180030286041c10481f1040a0d4c0028015006a017417e83bb0a9a0b742af84f500bf15145cb405d87ba0c9c426884f253a4a8456484851c8a15fc66d403585ba24a418f884d253a00d42af861f09ea55847688b78806b0b74494831f109e4a8424293930afe332200ac143020e070410281c306a603dc001820903e219ac00681ed16aa0c4c656401397a62bcc2a68bac800b050c08381c1040a070c1a98003040207c40028015006a2f4c009860f24ca417406f86e2806b0c9c426884f253a1fac01a83fb16022fd42c88e4507b625dc5e28bfd013a092c9534035a5422b2457b89290622227a00ac0050286041c0e0820503860d4c001820903e2005401a80130afe19ac006926b03da123c6c2403f8bca16642f54035824216f41938853103205ec4269295253a1c8c33583dd09ea142c01a80fd1c8a0374070926a806b)) (q (ReplayFast.packedGroup 6 0x372205ec107050902ce359805d28ea15bc0a480b3033630a40ed8cfa816702f402e8035016502f62b787930d663aac36684a9029200d46bc85ef16a60c34b3a80bd09ca04fc6bb86b70c4a09840ad808b074216843a940358f2615bc2f782d700ba00d46dc810727262d9a01ac7930ade052418085ef05ae00d4191400f825a003c089814105be4e4c6dd412d82ce04b400e87930d660b744799393109e342c97988311d5651d4051860104ce314a0b3c50905be06540309393027e09ec0ff8d0a825b18346de4113801e05046e7400f803a003c16e9393252236e2007c31d02da0c342848797289e044c0b382dd0b2604fcaf5939308821b846d780ab0f02003c15c82b70259059e629953318b1055e0018c5c829713a425480931cd905266df81491b060b04306843e8293042c16041419d1a36f4527814116c602c616f83010646213494a94b50a124a7479e8441109e4a843f594f32a3623ec71a85650d5e00bc2c980b1015a01a437485f10e8105060838512819b12a422540b380fe35f2049c4bf27c501763b68671028203aca2786b3020e15bc068814b0216083414e855b00ba3aec06683f5012602ca066c05d0eda19c40a080eb0d66042c106829d08861c4c23140938eda19c40a080eb0ade052422383f501260334209840326c617747ed405d82961db4338814101d61acc085820d053a15bc02e846282971db43388141095203aa059c0b315e202e457c40b3816a02cc5e64141828200720a4c6892cc1050e5fb8bb1173e094c57b414189521032026c2ff109a213c94e804c827f050469b851d05ba041c5a38d510a1204fa0a0c10b0a3904fe09f9393051e351c3708264827f2d1c28482be826334dc6bf948116a504a600e85430baa000c106840b0aa6036400981b30aa1049e34e85f10df61e6a082c4e703ee01ea020c7970f65009e0918148803f000c06c80eb004e1b8408f876d0f52007c2738041020a0ecc1b582e50ad60c84a3f884f10a2180430c87c7071210b427783f104d60da424181570e5611b411941058dc2047c1838105094a1344a1b890f12224a843e388fb11621ab426e955909b6125c39585c1041a1192082c6e12ad60c82020c51b020a145a013c0eb01b21db43d4812702620364075876d0f5208340fe82a3008200cc85b907323be409c01381288263146c1d986ed09a104a681380d9041a03ac0b283ff0806130c8e991fd2392113c3468354803f007c38a81278e7a480208fc2df05d2129208cc4e30ad651fc0a3861905c903ae00e80ea820b141414740eb81d603641c1850509be0b74ab0866303fa150a075c0eb003a04141e540eb81b2083c00e80eb0a31044e284833281d703dc210858b05b607c42ef40d981b20fdc08984f301660c1407582c30a0e249a089c105058603641fb84d505f609c4075c19b01d60bb416180d907ee044c14b810509e60bac08c87f708fa0e8a089c11307a603641fb94810745046616184e725421dd43f58e3501b20fdc18287611d2a084c3dd81ad0006128208bc0d1055903ae0cd82c309aa03641fb801d01d613fc1d18951109a213c94a87eb254253cca8d9437281e02741e9841905b207c42b940eb8586135416f80d907ee13540a383a281b301b406c811f09e5036607584d501b20c041d140d981d6135408b83d30442036408c822101b2517c27f831709aa00741d187ab0a021e34a4886e126624c0c4ba90b682330b0c48792950231047e0759404822f007408b41199d2a16b417884a081d700740754113820a13ca06cc0d909aa0e8c161811307a60a442f4411381b2046408984d482330364a0284f281b30a4c1e9801d01b1045e06c84d5280a13cc089c3a31d1a210427f40d981d603640cd40eb820a13cc0fc828d04420bb42a08e950fee161206cd5910a8102460b9822d0516024481b40cd8c8606fc6a9400595fa2bdc0028aea813713b400e406b8336048c63e406388c21204345844480bb1e742ee83bf0eb61a94b1f404fa2aa444406e8ff68093473488d80dd202d00ce019840b06160eca019c30105fa0c62015c7630ec20e0a00ac6330225004e009802b002a041400e867100060b94ac289170f9a16ac17288410b8e075a015c015020a000c252401580261cec00981a9020a1a2c45084dd11fa4a5408283b3003a19c4ac4851b1082144408b81d50ca622942684013820a0074001824e800b139c03b862e800700ac0028205002603dc00a80030286041c100804916ba2d5457985bd0c1e00ca024c005040a004c07b8015000607c40d48049009e32e2019c4170ba100ae0028205002603dc00a80030286041c104820103e206a4175802b009232e45208bdd0066363a024c05d143601ec656402b96aa2c84274809b16c2047c2af4013828651d40a18005002a000c0838209040207c41028013005601246568cb509ca16f4031857f115e32bc10b8c8880c732b427285270a4232e4a998caf085a3ac43f48ee7191255e4300800d0199012601580490a9a362a024c02b05ea16f4024804f8a9a363a024c655296e0334a0189110c021f1c02795790d5a1b5c152872d01ba40749e5902080572d745aa8b210b7a13945b0830b0caa51a448789130fd6235c773867d06ae2cca002c015000a000c0a18107041208040f8820505ba012417a802b08a2018c9c9806b0566) (q (ReplayFast.packedGroup 6 0xbe0e5813d067a2302015c13d003617ac24e802a803701b409e82ed01b2004c001811d051a0c3caa1801b005e011ca2b80cf00f9011e036813d00060bb4146801b023a50bc03e402f827a01b408e807d00aa11bca17854a8037088475e93eb27d9002603680030012006c17682970daa127c01582210e1609fc023402b8baa083c06c80130ace07e400e802b0006058c031806705d600ba031c101291100be06c8013281e243c9508329114200ba00dc00900da000c08680910026163401980eb023e006c23284a508160ecc28d940f0cc6086a00dc321109a213c95087eb252a004c2c680eb0122546c0f48e350036018ca07855280c71a2c0d68537029e109a00dc2e50d160e22004c01b00c6002406c801300d315e408b406788c2146441f83ca80c7002406c801300da0074001801b0baa0bb411082910daa0954090806309fa0e0c11d83ca80c711ac2ab82e5005f01ec25b401b816600260368003041e07f405c810d0012007416e831700660c9442692950036150ca07838280370b7419288510fce214c40c884f0fd61b5414884e706e653cc300809d04b2048475e844b2aee120c255806300ca05dca8880e480130074148802b0066097c205851107661b5428084a50326007407b84e7023e1384115940f0cc6243c00d87eb25421eec0338069010a53cc47d86a1011e00bc00440b98172083c001867101d6047c0fe8147026a1584190884d1046046428a841d09f6198c42f4147800607f429d84c108ce145a09ac493028e116a08cc5610642214c40c884f25421fac33880eb028e046417281010712139ca8d84592c86019409a40b983fa083c232851b0a22168c05c82190765064634493a6831744bc0679228830f1ce465a410982121ccc47586310c7e153c38d400f875e003a0c1c5bf001d05fe20d800e82fb125c0074179873e003a0bac48d001d05ce1c9800e82e30eb400741698756003a0b3c3a7001d05962e0800e82af16ec00740f98e6a061a04dc4f101f1004604d801082ab041c00941518d6600720a7c30302a9052e273826a829337e46ca8c6f03b638020a0d4f31bf502ce05980d8827f4f4c216889c827b000c10840d78342035c098c5cd0321030e061938e825b089c38686a729a60f4406541279b2a2d743158daa82274a445ca410587ea22dc06d80dd1fd903e63628f5e807f00fc02ac0550792003a078c66f0ef215fa05ec4e507ce03c2059c013021902561b7800e8123041c00981fd01b1020e1c184df0976104429f406580ca003a03fc3c70122003a03ec3c3067e003a033d2f30fd60252030c4ef09ce4a84135951b099e060a007c00f00c2360c030800f00fe2d4c07c8d79010604fc1838105017a02cc6c0807d00ce35f2082c061001e01fc08240f9801e018426d80f9020e2d4a07cc00f00c2136c07c84e9022602f40598d8100fa12646be411381f2003c030810581061c740984083801e018426d807f16a604146c0808303f635e2041c00f00c201fc5a980832a6602f2082c083017a0184007807f16a6044c030800f09b6049c3cb8d7d025a04146bb412d80c2003c26d81270f2e35f403f8b530ca6500c055814f04c9049e007806109b6142c24d8126820b0184007807f16a6153432f81051955049e00780610bb6136a082c1f11881020e030800f01063604059c00f00c202cc26d408380c2003c03f8b53061a136c03e8d7d0f3a019c2bf8d7880fb139c1758061001e2d4c509948b2536194c487808300fa500c71786110681019e22884e7001e018426d879d00ce59d404e814b19f501fe0078061020e136a030c10b041e00741e2816909f2036415381f904ae0414160404d85fe178c026400f824e003c0308cc700fe2db43388f5508d2055a093c127025a13b400781491b9a142c24d8178824f04b408382dd00c2003c09681491ba60f743da4061824e01840fe800f1b9a197c6da4061827a0bfc00781411ba604b40a481272a92213494e850b05b6126c216850701fa0184055813f08f6053e387870d002a04e20a0c00f029204f4266812c827b003c21f812c824f003c0ab403583be4b4a007c2dd2522050409e8035024e017405e9533001e08345f04141806a049c09687970afd04f601a812700ba02f40968797289e041c58682db2bd215fc5b14127827a04b4093810716d5049e09382df06020c8c4278311025904f6093812d0a1607643e24127824e04b401a8107027a0504007820d17d1050601a84e7025a1e74274855f0952131c135884f0329049e0968035020e04f43ce8b6b12662d8c13d8501166a049c09f82910952053a09ec0bd027a2dac2eb8b62827b02f4a998dbd149e02c201ac12d006a02f47468db90a161f14426849b085a3ac40838b66806b04f46e58035025904f616f813d16ce55d409f8141001e36e45f2839d03360ac41364141827a2d9c0fd812c827b041c096c12d0581049e18082df04e205940a882ab051e049cab0412d825a05a400e83c506020b7c191884d252a503c0fe8256825b00741e2830105be13e4aba813f025a003c2898433073a3914137929d056221349ac8256825b04b427c801d078a04f412b82df2aea04fc3858509088202ac4b7806c825b00741e284f9054e02c405e4113aa6635e205ec285017a042c6bf40bd9ba202f45b4813d198607c462c81db03fa) (ReplayFast.packedGroup 6 0x132429487430e7e0bbc0024017800601d417b8007095204dc09e84e9017201241b2835d002e19043b581a30bfe1324b148529015204340f1880a8093001c25480cd0016536200bc0070952000c31e916f026e01d409e80b90092014442d801702b6057c0868752802f216c0988137053a005c3dc810a8093000c05c8007095245bc09880750a920b84217829d01a21af400593070091042e1ca8004809347c401d83fd0091025e003810b020e12a400192e1012e1e4c3668eab01260084a124097a5c2001c03a813d03ca07840f384a9000604dc27480b905ee4b9c0ea81310176043429484cb05aa0014254809322f2043c3a3967d012e1af2086c131021a00160028b00821b45e43a6810e8217041c2289115263e02340034107820e07d433581f5000e12a422880b90006042cadb8641026208bc930905923e2037414a80d1227d042e0ba810b03ea02e4117410ba3c64134924818d02d2497a083c1f5000e12a422880b90f261b3408480930cd61af4117800b020d042636680070f2612a400185e12b6e502c3a982950211041e228817506fa478c0c6808c81cb039405c807516ba2e340018103962e0b6c08941018006001c25381a681f717ac032818302fe4102072c60d01ca114405c8075024d03ae00393b702760322072c0750006368c63e81452c69036632992db0d021bac4698b57252a1e0a064c00709d612f429440c58f062df205fcc732bd6376a017c02f18fd01c6585807116b502e608380068107020c6324081abd2020200cc075000603dc00c8c490c221094097406780ce4142019c17d006502ce917922922ee48aa03ec57100f9029e2d78157094e239200ac7930d6e054475582b309521b3413082e10c4a0ae400a815b08f100b63c9805d09521b343ab875d2cfa16741ae802c812313bc1f7408f8a16128cb26408d895201fa045d07d1fa605c483f40858b621bbc395408398d212bc041812f0f8a3a344278c5f0622126c0208c668107020c426929502aa2c3ca458c68810723cc0aa8b0e806301d40188155000631a45bc8ded1b1e334c0fa8bf7036638a46f7884f02a24bcc418821d1a3900c6003810700ea000c041803116aa2c3c5ba808b010a2dda045c30b0bc5021603a8b5505ba001c2b783e116dd00c632a867100ea072c09e816d000652d448a87fd0cda310c01880f71b1601d4003856f069a3612041c07516f215746c7403183261954a5a890f25424bcc185876305d2088c35588d10f761dc401886a1025501ee2f5816500ca407203ac10b000d01b604e8e6c80d30b74a1a4067a0820f7c7ea4063832607744148052809b2e9c5db82531821011e0be81650d2e412201ac5bd0dd608e424782af0e5606dc41088f680670594395401b8eda004c16e9291000e07d4048801b16060c9c42988d72af21b6c30080090057129c245401b85ba07d417f94f7109a214c94e88d71c8a0bfc0a8850701fa3cf4055801b1c022ffcabc85bd0c0209a4341401b82ba55e436d82270029004e00881f903ea07f40038003025e004c63f8c4905ba006a009c01103fa04bc003809103ea004c16d801b171e53dc426929d05fe39146fd850b093610b47588e12803702443b38327109a4a7494a801b172230349c995790db637f4300866f0a1610b401283ea8037054407d8767044255e4300862500362e3457e8e8d004a2df4285842d07d603c200dd57b1d2e02ac37084790115004e003801103fa04bc27581f9012207d400180f717b22d6c3b381511b46369ca998d930a16004c24d842d014e55e436d80f1114609442f5817d07d63ff4720807e802708840f7401183f202440fa81fd0006004c00d802b01ee2f645ad8da70a120c340a88da305e61d9c1108edf0fd24a7494a80fd1d2e596ca5a80ab0dc2364c32380108057000c0fe809103f2004c00d802b10962e42017c84b171d00ae00181fd012207e40098411003500460ae8035059e135c01286010bfe004200dcc49162a0bfc27282dd19021d7ca7b850900ea213422082d1011a01e2009c1f9012207d4001801301ee054400d8b9b1616312c62785bd082e081a00dc2f30ece006c8d888d48037184c0fc81f5003e006c5ee401f8c26007620b8242803700940b589808027004c33382dd2522000c0a881f51756321419385bd10a6235c1ab80be80270244001866716321564643400982fe060c34140078012083406c8013041607d400e80070c4603da003c00903ea04a4001820b041a036400d8013000e09e427b40078012083406c801303ea001c001820b0bc6006e0098557094a177c25b82dd000e01341924009801200ac00d8047005e07f41078671003a000c00f80830066139c031806706e6186424a82e51d1a1452033c4d10a22519c1d94063823e243c48b92a10f9a22c419084a4808f006c0fe820f0ce2000c00f8047080a1254268846706d5011e023840b083a3a3418c404780660074023806301ee0ecca3380c5121d018e0238033003a0b7419095e9109e03141c140478a2a144423384fa803f143c00f80c9062e040a017c1fd041e137416e842726e6213494a940f071100ae00483350037006c2ea80b28037072c09e83370396006c09e80d9002601a4015800301b2004c0e5813d003601a4031801d008e00ba031c01309021ce4239404782c612743d2857d0c29)))) (q (q (ReplayFast.packedGroup 6 0x2e403a8003002e003c07b8b5b16161a2c5aa8101017201d40018b0b0c2200d2007c017002202e4001800f02620c9c42792a12a362c644c48b76801f005c014832710a621cc0038011000a123c22880030202055c04a802102fe0d440074029802202e40018b15171e10543458327025e018442740178c1a01d46d380110052004405a8017000900d60ab817f0ba100a603a80f700060064a8d89070f96058200bc48f020200e2008c0750172001401a871d08a2000c00b80b5007a0044a998d8f01ea1c540688c4f00ee41aa00bc0750172001401a8029091e1c74228800716c2005c37580371642029c1858648806f02e403a81f515e616f439588f1252a4b52008c0750172001401a80290eda123c00180372a66313c01e8d8f09ca20cc1508cb90022342201ec00700ea02e400280350052123c01c84a706ba4d7c2e4802a807311440ab809502fe02cc0c79375007900de03a80b9000a00d40148007091e11445b080170a021bac0cb8b330db600ac0ab8b6102fe036200bc035017201d40018b0b05ce2d84002802900e22d5403b8016806b001400182dd2bd24e4c05c8b1b000a0c9c42988d7109e1fac16e9393017257a40038edf006a1b6cabc860117222de4015815702fe1a0a01ac00505ba00d40378073064e213c3f58edf10a21f9c9c980b92bd2123c2288007006e589c07180e7096a02bc05b895317222de45a187770072129c3f8835d25fe122c04d94d906f20cbc9df403990a21f1c24780850172254c429806502ae2c0c36881f501a62cc432681990c0e17ca01bc0b901462d0a01ac327109e1fac979884d11224e4c05c95e9039a03bcb21809d096212cc1f180350c0200da01ac1b502422d0c17986db04b608845a840178a0202e403a8003002e2c2a014cb5b2a66369a00bc81d006a25f4590400581ca001c254808d000e01f401c80e5002e001405c8075000602440a88641045602d42818451017600a47fa8eb901be44848758299052209241268245047e04f488b914103be072c2b69119018e05bc199964a805300a402d80cf2762026436a86bc805303441108029069e0544320807f0bc24cb409e86d5062a09649d8805917f60a0a046c45101ca02e400b8005016a054401c808d0052000c32091e1012300e4072801702a20014228800300320684b1a8407253a21344c1408d80061904834912f22720f7c0d08097025d01f601c845101ca001405a801702ea023403f80b900fa0d3c9a9800302a21904101812f08a2039405c8017000a02d401c8175011a01f4014800302a219048ea80910342025e33a94028123025c825408d830201542cf8381224a44bc0bc8ff28073039400b8005016a114405c8003000e12a436a80a501220d740ba803906da033cb31818b1fe605a489b403986ba05d4254815108a2023403e80d105c200e40c8859b027101f6894912f02e63fca02fc4ad07e24bfc02a87b7029900861f892ff0a7a1edc1e7825d00fa014200bc05f000a000c03a8021002e296405a850307da0034a018049924e012204bc1732465017e0018075000a008400b82eb272607d40018075000a008400b80b50a06017c05a850300ea000c186834d0fee4a84493819b1142309a02fc04917ba313c09184e70462249a010c005016a03942288003000e1e4c02f84a905661b3475582b7057600840168631262a09841a681eb0fee4c0c3f580970ca6425489983ff2255025e0d58edf025d00b60fa8075005a001a010c00701ca12a43c986cd0042114400280b500ea04f4006866b021205d4130913a80bf039400280210092001c03a80031b4e313c02f81f517ba04940168d8e80bf000c03a8c4f1b4e1ce465c404980ea3422010c60d0009005e07b80d52725001607284510172001c0028151009202f4010809d09d21b54736843100be005c14883270e32213494a81d10172000c27383730c020cb4098405f81720a6412c8189020a033c03f4021804202e4001805f03ea025a010c00300ea539c05c8327109e1fac1ed94f316ee2e5c080830102ea008202fc0030172017c3f5884f0151017e001807529ce02e4a7980f3171e2cbc258805e817b12a400340a981522c644c18b968153582cb20409796022bf42e58aea8093054405c80750006001c5ad8b0b01ee18445b08501114223f4482929511ae3bac59081f515e601242568008809301d405c8b5b00062c2c0a880f70c222d84450850111fa4a547758b2103ea2d1414886e3002f000c04e86d526b500160728451017201d400180070952041c09b8097000a05d400b804929ce02a403280bd16b62c2c59980f70c2210da05ec0bd01462d0c0cd8b4101d22c1a05ec0e70fca1f9c3f5885129e60c7c1808b9681532bcc57795d7160101263c98eaa802f11440838097000a01d409e80070952000c00b80490a7a00b6016801505390126a89825d00fd008603287c2802f001c25484e9000619043c980930181001600384a9017201d40018017000a1e4c15986cd1d56024cb3e82d70c02008435e8351013a01240978b7916aa076c587404989ca0f3407980bd0fde416c43c86e6802f176422f4005800e12a400181370172005c3608049030a18f442d80a906ba04c4b0c9303021e0012054c00709521662024c007095213a42a381b900ea04f40d180b90006001c09886410bfe) (q (ReplayFast.packedGroup 6 0x11dc23d83b906ea0ddc055802b00a2008c11487430089008628586410a7a4c5402f857b07d20d840a9863d09b23b6c1bb8e76803b001c00180b9002e000401b800b001a00740d38640803b001c2858017006e0084055800301720004005800d004a1d3439a847707724efc00e91d8804b001c2858017006e0084055800301720004005800d00aa01fcab78377005600a42218025008900ae33285fb29d20fcc00e80ba805321d49d480df220a441c3399108804b0a6c9538291261d0036285800d02fe008493e805b00aa4c4c409853d10ea4ea406f8171220a475c221930f05220a6a010c9030075007605c80750006173400c81a101ae539ca01878508810036285808f08ee03e403f400b800e00dc00580170a160034000801d02fa055c0bf91d5248a0634262813e803b001c01b800b001a1e4c000800f02da03ea006d55906ba1de49df400b8172002c0068007006e1e4c19388510f8e214c46b8819109a4a740018083076a0b74000929116f237b439c850719a611fc07e81f501562fdc13285bd05521b8439580dd01b605ec0d78068801b01d405c800b085a001c01b87930002005c28580031b16310c5aa8d8f05ce3ac43f4881511a623c439c929b058e32b405581f504ca2f4c37085bd05521cac06e80db02f606bc077400b8016000403a8003001a197c627400d8002197c272800b085a001c00080170a1602e403a800316163ac43f488d31dce309cabc86010039002e21680070002005c28580b90006199c27283272b82213442787eb07b6027495386db18623ac45834001800201d40058da701722d6c00680f703f6001a006c0170a72001a005c2dd0172000400b80070a1613a4216856f001653dc426884f1d620b34709400b972207cc5c74001801a0c9c42887c70fce005c000842d000e00940cd850b005205f44f080ab04ca518c37085a90e524c4c356800b254d003601080b900ea000c5ad8c4917b207d4659800d08d1008600b8001085a00940cd807502da0a9403d802b0042564409780f70ef60d7401f402b82da005c000842d004a01d4152807b005300dc193884f0fd6000c000819b002e028c1ed812f0b9e069a012c00709d202e403a819b0006003c0358c7d1b462e340b682db2b820a9412884b1057e013a000c42d002e001c00180b9005200ac01b802f0dba04cc000850b006a55e436d860101e202941f580ed004a163c011800f111605f419c8f7d02d23e5a01ac00700520c9c42783110172000c5c78c7f068a141c6748333002635c2017c42d09d204bc01a802e806f15fc003402f864e108c0174035aaf21b6c8c5402b8172005c0038003064e213c3f5802b025e0c4404f802e805310b400b8003004204bc014802b8112069a014c07501722d6c6d1800709d2000c0be802903ea32cc04390cb21663f8c0b4818d21ad00a62f58bd904a201fc9868ffc804301d40018c491dbe1fa405c8b5b085a005c003850b1d62369a00bc49b000d003e05c80750006003c5ed8b5d189608340fa81871b45003e0078021002e02e457f820d171900860fe81f51811005e00780170a120bfc0028007064e213494e929501fa3a5c05586e1004208341328df88043000c02640179c2208346084011868a3362007c00f0172000c0818003002230843368c8480230c9c426929d03b63b44677400f800607d45d381db18210016002820d01720084007801705be00449c980288043003c00b82df2726004400281fd041a001c22880b900060f7401084e72bd60c7ca41963d06e60fe442786ad0c0206bc030802b07e2019475e8527200900a657f95e91605005e0148011001e00140fe80b905ba0f7418f884d006a4a5400b4035800a001c3cb800f000602e4008802103fa0f7422895eb07f200ce31680ea80531834007402785be1622008c007000a1e7402e800f03fa02e400182dd2726009c58c8b2f07f657ac5bb8491095213245cb86630021009e00782dd000e00143ce81fd017213a42af84a9098e0f7418f814b109d008658b8e8d1635005e5cb94931725003e00780172a66001c0028075004e03dc3cb8020804f005c007800503fa083400380750006313c013868b094e0b4c6c74021802e001c007800503fa083403a8021094e009e24780b507da2f7479680651f81008600b848f000e13a4007800503fa083403a80030a52313c5ee842b20ce3f8c03b80651196363a00bc00709d2003c05a8503000a07f403a8017004201743ce84a901ee0fb4049941300da0122010c005001e140c05a801700ea36aa00bd57b0ff6209c186800709d207f403a8003002e01743ce84a901ee024c4939413013a39b461380631911005e0fe8075000632d4625819300a5003e05c807516c2000c585800503fa2c840c98007001e2d7402e879d095203dc2af86630992004420f8b5480230014064935f0d1205d4025400f817201d400281fd16422d841858501041a2bcc0018b0b000e123c375800f16aa198c3c7890f12221fac41892a10f8e00443478033094e012a008c2e7002203dc27394f3006602740ac401185ce098c08d8b330d5a028ca59400f800a083405c807515e607f45908b610616000c585821f01ee18840138b32800b00140078e8d2a66001400786eb0022123c05c8075000603dc5ad8b0b114223f494a94a9006e2c82007c011000a) (ReplayFast.packedGroup 5 0x140fe871f0b0e0322008c00901720004002800f03fa00340088b7e801f002416e80b9000a0004358831f109a213c94e87eb001e37f45be957b015a004c6fd814109ce028403c40138eda001c00780b9000a000403a80090d620034af5812f05ba0c7c426929d1bfa2df4abd80ab2a4a11f46af92950b2652d4370864701c24b4c0fa8013002a0d1c2049303054a472a007c0b9000a000403a800900060b74358831f10a6235c426929d001a00640a4801d001e2e0c05f8507068a4d7407f8cdd1aca07d400d8bff054a529c69182a90b7a0f9430093830bd5006605c8005000200240068019003b076c5c181b31c05006605c80050002002400182dd0d620c7c4269295001a0544062800f017e00b400bc34519b9003e2868008801b00240018001000a02e458882dd29ee213494e800d03fa3b4460d400d800a000c0008c6d00121434639400b800200142438cda8013001400080751b320014001800100ea311405c8b5704a632bc0fe8d932916244c46b8009003e3612004c009000a01d400080b916ae000c6228253195e07f46c9948b122a1ff448988d70ca607d45ea8007253611f469d80151b2a0aa42de860100ae4e0c0bf4009800a01d400080b916ae000c6228253195e07f46c9948b1226235c48792a103ea2f5407b88b10c223614080800880030034003800109d6005c2858e7f0d2a0fcc1e784d707e21f5419686e5041a01d49c1836706d2002c151812d01960144387847a8017000410681fd000e005c285800d1cfe1a5c03f942f0d2a0fc43728355001e002c0be91e0801b005c003850b000201040fe820d017201d4001800d0c020064274892509321a3c34b805500fe55bc1b18365285e0ddc00e83550286185c193884f06222ee458086611751007615282a30186008c0d280510e1a1b2200cc037000208340fe8007002e1a5c03f942f0006015475e868f0f3a0034300800b00ca06c41408ffd008e059c806806720a6074c667400b800208340fe8007002e1a5c347879d0006003c0be804b003200740b4800b1fc5007620190d6803301fca1780551d7a022c8d380432196074c0d78b98801b005c003850b000201040fe820d017201d4001800d0a521a5434b805500fe3af4a17810f0c2e050c193884f062226245d4400d89d2001a005c403207d000600380370a4a10b4005803700ea1e9c003800b006e000400b80b900061c74006801d0032008402f4019882e02e403a8025003200c428680f716aa0bac2fb401980ea000c00c81a129ce4a42012c4170ca619d40184021800e000c00580b9002e000401b800d003a008428583f30faa0d841af83cf0686))) (q (ReplayFast.packedGroup 2 0x403a8009001e07f438f800d2bd6083400384e9000618843cb95dd054a00445f684531a29004600780070f2e00ca005c00f0022017400780b9000a0004338800d00262e0400582531c05004e00781fd000e003405c8005000200443ce80130d1604446ed82531991004e003800f09521e7400480b90002) (q (ReplayFast.packedGroup 1 0x3c0fe800717022e0c0138b26800f002400580030002001405c800f03fa1c7c00682dd002e0c7c42692950ec6020408a80b08007002c38e80b9000a) (ReplayFast.packedGroup 0 0x602e400280010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37085 : (runProg 6 (evenMask 217) (s37085,get4 s37085 0) p37085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h64 h72 h76 h80 h88 h103 h106 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37085 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R Z6801 u68 68),(R u1 Z3 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4495,(R (R Z7732 u28 28) u64 64),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u39 Z1986 39),Z5408,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2734,(R Z5861 u127 127),Z2734,Z2734⟩⟩,⟨⟨Z317,Z3684,(R (R Z7012 u70 70) u104 104),Z317⟩,⟨Z1407,Z4605,(R Z7851 u64 64),Z1407⟩,⟨Z2241,(R Z5505 u127 127),Z2241,Z2241⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6148 u71 71),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z750 u13 13),Z3875,(R Z7246 u28 28),(R Z750 u13 13)⟩,⟨(R u29 Z1557 29),Z5206,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z5603,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3023,Z6426,Z3023,Z3023⟩⟩,⟨⟨(R u88 Z1020 88),(R Z4310 u127 127),(R Z7551 u64 64),(R u88 Z1020 88)⟩,⟨Z1815,Z5301,Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z5715,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3208,(R Z6607 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,(R (R Z6835 u28 28) u68 68),(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),Z4520,(R Z7753 u64 64),(R u93 Z1281 93)⟩,⟨Z2042,Z5428,Z2042,Z2042⟩,⟨Z2762,(R Z5974 u68 68),Z2762,Z2762⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3739,(R Z7089 u71 71),(R u14 (R u12 Z470 12) 14)⟩,⟨(R Z1463 u76 76),Z4678,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2273,Z5526,Z2273,Z2273⟩,⟨(R u49 Z2902 49),Z6212,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z883,Z4195,(R Z7348 u28 28),Z883⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5224,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u80 Z2471 80),Z5639,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3055,(R Z6506 u28 28),Z3055,Z3055⟩⟩,⟨⟨(R u93 Z1082 93),Z4360,(R (R Z7587 u28 28) u64 64),(R u93 Z1082 93)⟩,⟨Z1832,Z5321,Z1832,Z1832⟩,⟨(R u113 Z2605 113),(R Z5746 u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3309,(R Z6652 u64 64),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3591,(R (R Z6857 u68 68) u104 104),(R (R Z87 u68 68) u70 70)⟩,⟨Z1341,(R Z4549 u127 127),Z7789,Z1341⟩,⟨(R u106 Z2180 106),Z5454,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2784,(R Z6010 u68 68),Z2784,Z2784⟩⟩,⟨⟨Z551,Z3794,(R Z7138 u71 71),Z551⟩,⟨(R u93 Z1489 93),Z4704,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z5547,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u106 Z2975 106),(R Z6292 u64 64),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z936,Z4234,Z7389,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5245,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z5660,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3090,(R Z6538 u104 104),Z3090,Z3090⟩⟩,⟨⟨(R u88 Z1132 88),Z4403,(R Z7626 u64 64),(R u88 Z1132 88)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5343,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2648,Z5779,Z2648,Z2648⟩,⟨Z3327,Z6694,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3637,(R (R Z6888 u70 70) u71 71),(R u12 Z149 12)⟩,⟨Z1375,Z4577,Z7823,Z1375⟩,⟨Z2211,Z5476,Z2211,Z2211⟩,⟨(R u39 Z2806 39),(R Z6080 u70 70),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3845,(R Z7165 u71 71),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1505 29),(R Z4726 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5578,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z2999,Z6388,Z2999,Z2999⟩⟩,⟨⟨Z981,Z4273,(R Z7523 u104 104),Z981⟩,⟨Z1751,(R Z5267 u127 127),Z1751,Z1751⟩,⟨(R u49 Z2525 49),Z5695,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6571 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u88 Z1178 88),Z4452,(R Z7713 u28 28),(R u88 Z1178 88)⟩,⟨Z1943,Z5376,Z1943,Z1943⟩,⟨Z2674,Z5809,Z2674,Z2674⟩,⟨Z3385,(R (R (R Z6740 u68 68) u71 71) u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R (R Z6810 u68 68) u104 104),(R u1 Z18 1)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z4506,Z7737,(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u39 Z1996 39),Z5412,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2742,(R Z5865 u127 127),Z2742,Z2742⟩⟩,⟨⟨(R Z321 u8 8),Z3697,(R Z7029 u70 70),(R Z321 u8 8)⟩,⟨Z1411,Z4610,Z1411,Z1411⟩,⟨(R u12 Z2249 12),Z5510,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u88 Z2870 88),(R Z6160 u71 71),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u80 Z813 80),Z3879,(R Z7268 u104 104),(R u80 Z813 80)⟩,⟨(R u29 Z1567 29),Z5210,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),(R Z5607 u127 127),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3034,Z6434,Z3034,Z3034⟩⟩,⟨⟨(R u88 Z1028 88),Z4326,Z7557,(R u88 Z1028 88)⟩,⟨Z1820,Z5305,Z1820,Z1820⟩,⟨(R u49 Z2577 49),Z5721,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3233 u64 64),(R Z6614 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,(R Z6839 u68 68),(R u1 Z37 1)⟩,⟨(R u93 Z1299 93),Z4533,(R Z7769 u104 104),(R u93 Z1299 93)⟩,⟨Z2083,Z5433,Z2083,Z2083⟩,⟨Z2770,(R (R Z5986 u28 28) u68 68),Z2770,Z2770⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3759,(R Z7098 u71 71),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1470 29),Z4684,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2280 106),(R Z5531 u127 127),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u113 Z2933 113),(R Z6232 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z906,Z4206,Z7363,Z906⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5230,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R Z2482 u104 104),Z5645,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6514 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z1095,(R Z4366 u127 127),(R Z7606 u104 104),Z1095⟩,⟨Z1836,Z5325,Z1836,Z1836⟩,⟨(R u113 Z2615 113),Z5750,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R Z3313 u127 127),Z6660,(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R Z6863 u68 68),(R u1 Z91 1)⟩,⟨Z1347,Z4553,(R Z7799 u104 104),Z1347⟩,⟨(R u106 Z2185 106),Z5460,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2789,(R Z6018 u68 68),Z2789,Z2789⟩⟩,⟨⟨Z557,Z3806,(R (R Z7144 u64 64) u71 71),Z557⟩,⟨(R u93 Z1493 93),(R Z4708 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z5553,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u106 Z2982 106),(R Z6360 u28 28),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z953,Z4239,(R Z7493 u104 104),Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5249,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z5667,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3094,Z6544,Z3094,Z3094⟩⟩,⟨⟨(R Z1146 u70 70),Z4415,(R (R Z7696 u28 28) u64 64),(R Z1146 u70 70)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5352,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2652,Z5783,Z2652,Z2652⟩,⟨Z3335,(R Z6700 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3644,(R Z6925 u70 70),(R u1 Z195 1)⟩,⟨(R Z1382 u28 28),Z4583,Z7828,(R Z1382 u28 28)⟩,⟨Z2219,(R Z5480 u127 127),Z2219,Z2219⟩,⟨(R Z2836 u103 103),(R Z6092 u70 70),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3854,Z7181,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),(R Z4732 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5582,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3004,Z6396,Z3004,Z3004⟩⟩,⟨⟨Z986,Z4277,Z7535,Z986⟩,⟨(R u106 Z1756 106),Z5274,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2529 49),Z5699,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6578,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1187,Z4463,(R (R Z7717 u28 28) u64 64),Z1187⟩,⟨Z1956,Z5380,Z1956,Z1956⟩,⟨Z2678,(R Z5813 u127 127),Z2678,Z2678⟩,⟨Z3451,(R (R Z6744 u68 68) u71 71),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z6814 u68 68),(R u65 Z23 65)⟩,⟨(R u88 Z1249 88),(R Z4511 u127 127),(R Z7742 u104 104),(R u88 Z1249 88)⟩,⟨(R u39 Z2003 39),(R Z5416 u127 127),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2749,(R Z5870 u127 127),Z2749,Z2749⟩⟩,⟨⟨(R u1 Z415 1),Z3716,(R Z7059 u71 71),(R u1 Z415 1)⟩,⟨Z1443,Z4615,Z1443,Z1443⟩,⟨Z2259,Z5516,Z2259,Z2259⟩,⟨Z2877,Z6170,Z2877,Z2877⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3883,(R Z7309 u28 28),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z5216,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z5614,Z2435,Z2435⟩,⟨(R Z3046 u127 127),(R Z6446 u64 64),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z1042,Z4336,(R Z7579 u28 28),Z1042⟩,⟨Z1824,(R Z5309 u127 127),Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z5738,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3301,(R (R Z6626 u64 64) u104 104),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R Z6844 u68 68),(R u1 Z41 1)⟩,⟨Z1317,Z4538,Z7776,Z1317⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5442 u127 127),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2776,(R Z5994 u68 68),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z517 12),Z3763,(R (R Z7106 u64 64) u71 71),(R u12 Z517 12)⟩,⟨(R u29 Z1476 29),(R Z4690 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2297 45),Z5537,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2950,Z6254,Z2950,Z2950⟩⟩,⟨⟨Z924,Z4212,(R Z7371 u104 104),Z924⟩,⟨(R u88 Z1643 88),(R Z5234 u127 127),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2494 49),(R Z5649 u127 127),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3080,(R Z6522 u28 28),Z3080,Z3080⟩⟩,⟨⟨(R Z1116 u24 24),Z4378,Z7612,(R Z1116 u24 24)⟩,⟨Z1840,Z5331,Z1840,Z1840⟩,⟨Z2633,Z5757,Z2633,Z2633⟩,⟨Z3317,Z6676,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R Z6869 u68 68),(R u1 Z101 1)⟩,⟨Z1353,Z4567,(R Z7803 u104 104),Z1353⟩,⟨Z2189,Z5464,Z2189,Z2189⟩,⟨(R u39 Z2793 39),(R (R Z6026 u64 64) u68 68),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R Z561 u76 76),Z3823,(R (R Z7148 u71 71) u104 104),(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),Z4714,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z5557,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u106 Z2986 106),(R Z6370 u104 104),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z960,Z4248,(R Z7513 u28 28),Z960⟩,⟨Z1712,(R Z5257 u127 127),Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R Z5671 u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3098,Z6554,Z3098,Z3098⟩⟩,⟨⟨Z1165,(R Z4420 u127 127),(R Z7701 u28 28),Z1165⟩,⟨(R u109 Z1906 109),Z5363,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,(R Z5787 u127 127),Z2660,Z2660⟩,⟨Z3351,(R (R Z6722 u68 68) u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),Z3653,(R (R Z6986 u28 28) u70 70),(R u14 Z256 14)⟩,⟨Z1386,(R Z4588 u127 127),(R Z7836 u64 64),Z1386⟩,⟨Z2224,Z5497,Z2224,Z2224⟩,⟨Z2840,(R (R Z6126 u28 28) u71 71),Z2840,Z2840⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3858,Z7211,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z5196,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z5586 u127 127),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3009,(R Z6408 u28 28),Z3009,Z3009⟩⟩,⟨⟨Z993,Z4294,(R Z7541 u104 104),Z993⟩,⟨(R u39 Z1783 39),Z5280,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2549 113),Z5703,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3180 u64 64),Z6586,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z4470,(R Z7723 u28 28),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5386,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u49 Z2682 49),Z5853,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3456,(R (R Z6768 u28 28) u68 68),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R (R (R Z6831 u28 28) u68 68) u104 104),(R u65 Z27 65)⟩,⟨(R u29 Z1261 29),Z4516,(R (R Z7747 u64 64) u104 104),(R u29 Z1261 29)⟩,⟨(R u39 Z2035 39),Z5422,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2754,(R (R Z5958 u68 68) u71 71),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z3729,(R (R Z7084 u28 28) u71 71),(R u65 Z447 65)⟩,⟨Z1454,(R Z4620 u127 127),Z1454,Z1454⟩,⟨(R Z2263 u42 42),(R Z5520 u127 127),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z2887 u104 104),(R Z6192 u28 28),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3919,Z7327,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5220,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5621,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3050 u127 127),(R Z6498 u28 28),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u29 Z1057 29),Z4350,(R Z7583 u28 28),(R u29 Z1057 29)⟩,⟨Z1828,Z5313,Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R Z5742 u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3305,Z6632,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R Z6850 u68 68),(R u1 Z45 1)⟩,⟨(R Z1330 u28 28),Z4543,Z7782,(R Z1330 u28 28)⟩,⟨(R u106 Z2171 106),Z5449,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2780,(R Z6002 u68 68),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z522 12),Z3771,(R Z7128 u71 71),(R u12 Z522 12)⟩,⟨(R u93 Z1485 93),Z4696,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),(R Z5541 u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2967 u42 42),Z6276,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨Z931,Z4219,Z7378,Z931⟩,⟨(R u88 Z1650 88),Z5241,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2502 49),Z5654,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3086,(R (R Z6530 u28 28) u64 64),Z3086,Z3086⟩⟩,⟨⟨(R Z1121 u24 24),Z4385,Z7619,(R Z1121 u24 24)⟩,⟨Z1847,Z5338,Z1847,Z1847⟩,⟨Z2644,Z5775,Z2644,Z2644⟩,⟨Z3321,(R Z6686 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R Z6874 u68 68),(R u65 Z128 65)⟩,⟨Z1357,Z4572,(R Z7810 u104 104),Z1357⟩,⟨Z2203,Z5470,Z2203,Z2203⟩,⟨(R u39 Z2801 39),(R (R Z6058 u28 28) u70 70),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u12 Z567 12),Z3830,(R Z7154 u71 71),(R u12 Z567 12)⟩,⟨(R u29 Z1501 29),(R Z4719 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z5574,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2990,Z6380,Z2990,Z2990⟩⟩,⟨⟨Z970,Z4254,(R Z7517 u28 28),Z970⟩,⟨(R Z1736 u42 42),Z5263,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2521 113),Z5678,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3102,(R Z6566 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R Z1171 u24 24),Z4436,(R (R Z7707 u28 28) u104 104),(R Z1171 u24 24)⟩,⟨Z1934,Z5369,Z1934,Z1934⟩,⟨Z2668,Z5805,Z2668,Z2668⟩,⟨Z3372,(R (R Z6735 u68 68) u71 71),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3675,(R (R Z7001 u70 70) u104 104),(R Z270 u8 8)⟩,⟨Z1394,Z4600,(R Z7845 u64 64),Z1394⟩,⟨Z2237,Z5501,Z2237,Z2237⟩,⟨Z2852,(R Z6136 u71 71),Z2852,Z2852⟩⟩,⟨⟨Z724,Z3866,(R Z7241 u28 28),Z724⟩,⟨Z1553,Z5202,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z5597 u127 127),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3016,(R Z6418 u104 104),Z3016,Z3016⟩⟩,⟨⟨(R Z1013 u28 28),Z4302,(R (R Z7545 u64 64) u104 104),(R Z1013 u28 28)⟩,⟨Z1801,(R Z5284 u127 127),Z1801,Z1801⟩,⟨(R u113 Z2553 113),Z5711,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3195,(R Z6598 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z4479,(R Z7727 u28 28),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u39 Z1980 39),Z5403,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u113 Z2714 113),Z5857,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3463,(R Z6797 u68 68),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R Z6802 u68 68),(R u1 Z6 1)⟩,⟨(R u88 Z1240 88),Z4496,(R Z7733 u104 104),(R u88 Z1240 88)⟩,⟨(R u39 Z1987 39),Z5409,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2736,(R Z5862 u127 127),Z2736,Z2736⟩⟩,⟨⟨(R u39 Z318 39),Z3688,(R (R (R Z7015 u64 64) u70 70) u104 104),(R u39 Z318 39)⟩,⟨Z1408,Z4606,Z1408,Z1408⟩,⟨Z2242,Z5506,Z2242,Z2242⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6150 u71 71),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z776 u71 71),Z3876,(R Z7265 u104 104),(R Z776 u71 71)⟩,⟨(R u29 Z1564 29),(R Z5207 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z5604,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3028,Z6428,Z3028,Z3028⟩⟩,⟨⟨(R u88 Z1022 88),Z4314,Z7552,(R u88 Z1022 88)⟩,⟨(R Z1817 u103 103),(R Z5302 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),(R Z5716 u127 127),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3209,(R Z6608 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R (R Z6836 u28 28) u68 68),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),Z4530,(R Z7758 u64 64),(R u93 Z1286 93)⟩,⟨Z2044,Z5429,Z2044,Z2044⟩,⟨Z2763,(R Z5976 u68 68),Z2763,Z2763⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3741,(R Z7090 u71 71),(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z1464 u76 76),Z4679,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2274,Z5527,Z2274,Z2274⟩,⟨(R u49 Z2907 49),Z6216,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z894,Z4198,(R (R Z7352 u28 28) u64 64),Z894⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5225,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2474 80),(R Z5642 u127 127),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3060,(R Z6508 u28 28),Z3060,Z3060⟩⟩,⟨⟨(R u93 Z1083 93),Z4362,(R Z7589 u104 104),(R u93 Z1083 93)⟩,⟨Z1833,Z5322,Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z5747,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3310,Z6654,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z88,Z3593,(R (R Z6858 u68 68) u104 104),Z88⟩,⟨Z1344,(R Z4550 u127 127),(R Z7793 u64 64),Z1344⟩,⟨(R u106 Z2182 106),Z5455,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2785,(R Z6012 u68 68),Z2785,Z2785⟩⟩,⟨⟨Z554,Z3797,(R Z7139 u71 71),Z554⟩,⟨(R u93 Z1490 93),(R Z4705 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z5548,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2976,Z6350,Z2976,Z2976⟩⟩,⟨⟨Z941,Z4235,Z7390,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5246 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z5661,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3091,(R Z6539 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u88 Z1134 88),Z4404,(R Z7629 u64 64),(R u88 Z1134 88)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5347,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2649,Z5780,Z2649,Z2649⟩,⟨Z3328,Z6696,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3639,(R (R Z6892 u70 70) u71 71),(R u12 Z155 12)⟩,⟨Z1378,Z4579,Z7825,Z1378⟩,⟨Z2212,Z5477,Z2212,Z2212⟩,⟨(R u39 Z2807 39),(R Z6082 u70 70),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3847,(R Z7168 u71 71),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z4727 u127 127),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2337 45),Z5579,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3000,Z6390,Z3000,Z3000⟩⟩,⟨⟨Z983,Z4274,(R Z7531 u104 104),Z983⟩,⟨(R u106 Z1752 106),Z5271,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2526 49),Z5696,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6572 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u88 Z1179 88),Z4454,(R Z7714 u28 28),(R u88 Z1179 88)⟩,⟨Z1945,Z5377,Z1945,Z1945⟩,⟨Z2675,(R Z5810 u127 127),Z2675,Z2675⟩,⟨Z3432,(R (R Z6741 u68 68) u71 71),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R Z6811 u68 68),(R u65 Z19 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4507,Z7739,(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u39 Z1998 39),Z5413,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2743,(R Z5867 u127 127),Z2743,Z2743⟩⟩,⟨⟨Z406,Z3703,(R (R Z7030 u64 64) u70 70),Z406⟩,⟨Z1412,Z4611,Z1412,Z1412⟩,⟨Z2250,Z5511,Z2250,Z2250⟩,⟨Z2871,(R Z6164 u71 71),Z2871,Z2871⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z3880,(R Z7282 u64 64),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1568 29),Z5211,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),Z5611,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3035,Z6436,Z3035,Z3035⟩⟩,⟨⟨Z1030,Z4327,Z7559,Z1030⟩,⟨Z1821,(R Z5306 u127 127),Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z5722,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3234 u64 64),(R Z6616 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3543,(R (R Z6840 u68 68) u104 104),(R u1 Z38 1)⟩,⟨Z1307,Z4534,(R Z7770 u104 104),Z1307⟩,⟨(R Z2107 u42 42),Z5438,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2771,(R (R Z5988 u28 28) u68 68),Z2771,Z2771⟩⟩,⟨⟨Z512,Z3760,(R (R Z7099 u71 71) u104 104),Z512⟩,⟨(R u29 Z1472 29),Z4686,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u106 Z2282 106),Z5532,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z2942,Z6238,Z2942,Z2942⟩⟩,⟨⟨Z907,Z4207,Z7366,Z907⟩,⟨(R u88 Z1637 88),Z5231,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2490 49),(R Z5646 u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6516 u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1101,(R Z4367 u127 127),(R Z7607 u104 104),Z1101⟩,⟨Z1837,(R Z5326 u127 127),Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z5751 u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R Z3314 u127 127),Z6668,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R Z6864 u68 68),(R u1 Z92 1)⟩,⟨Z1348,Z4555,(R Z7800 u104 104),Z1348⟩,⟨(R u106 Z2186 106),Z5461,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u39 Z2790 39),(R Z6020 u68 68),(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨Z558,Z3811,(R (R Z7145 u71 71) u104 104),Z558⟩,⟨(R u93 Z1494 93),Z4710,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z5554,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2983,Z6362,Z2983,Z2983⟩⟩,⟨⟨Z954,Z4243,Z7494,Z954⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5253,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z5668,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3095,Z6548,Z3095,Z3095⟩⟩,⟨⟨Z1148,Z4416,(R (R Z7697 u28 28) u104 104),Z1148⟩,⟨Z1871,Z5353,Z1871,Z1871⟩,⟨Z2653,Z5784,Z2653,Z2653⟩,⟨Z3337,(R Z6708 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3647,(R Z6930 u70 70),(R u1 Z201 1)⟩,⟨(R Z1383 u28 28),Z4584,(R Z7829 u64 64),(R Z1383 u28 28)⟩,⟨Z2221,Z5494,Z2221,Z2221⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6100 u64 64) u70 70),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3855,Z7183,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5193,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2357 109),(R Z5583 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3005,(R Z6398 u64 64),Z3005,Z3005⟩⟩,⟨⟨Z988,Z4278,(R Z7538 u64 64),Z988⟩,⟨Z1761,Z5275,Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z5700,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6580,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1200 u71 71),Z4464,(R Z7718 u28 28),(R Z1200 u71 71)⟩,⟨Z1967,(R Z5381 u127 127),Z1967,Z1967⟩,⟨Z2679,Z5814,Z2679,Z2679⟩,⟨Z3452,(R (R (R Z6747 u64 64) u68 68) u71 71),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R (R Z6817 u64 64) u68 68),(R u65 Z24 65)⟩,⟨Z1254,Z4513,(R Z7743 u104 104),Z1254⟩,⟨(R u39 Z2031 39),Z5418,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2750,(R Z5871 u127 127),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z421 1),Z3718,(R (R Z7060 u71 71) u104 104),(R u1 Z421 1)⟩,⟨Z1446,Z4616,Z1446,Z1446⟩,⟨(R u12 Z2260 12),Z5517,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u88 Z2879 88),Z6178,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3884,Z7311,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),Z5217,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2456 u64 64),(R Z5616 u127 127),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3047 u127 127),(R Z6448 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u29 Z1044 29),Z4345,(R (R Z7580 u28 28) u104 104),(R u29 Z1044 29)⟩,⟨Z1825,Z5310,Z1825,Z1825⟩,⟨(R u49 Z2588 49),Z5739,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3302,(R (R Z6627 u64 64) u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R (R Z6847 u64 64) u68 68),(R u1 Z42 1)⟩,⟨Z1327,Z4539,Z7777,Z1327⟩,⟨(R u109 Z2121 109),Z5443,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2777,(R Z5996 u68 68),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z518 12),Z3764,(R (R Z7121 u28 28) u71 71),(R u12 Z518 12)⟩,⟨(R u29 Z1477 29),(R Z4691 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z5538,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2953,Z6266,Z2953,Z2953⟩⟩,⟨⟨Z927,Z4213,(R Z7373 u104 104),Z927⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5236,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2497 49),(R Z5651 u127 127),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3082,(R Z6524 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R Z1117 u24 24),Z4379,Z7614,(R Z1117 u24 24)⟩,⟨Z1841,Z5335,Z1841,Z1841⟩,⟨Z2637,Z5759,Z2637,Z2637⟩,⟨Z3318,Z6680,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R Z6870 u68 68),(R u1 Z102 1)⟩,⟨Z1354,Z4568,(R Z7804 u104 104),Z1354⟩,⟨Z2197,Z5467,Z2197,Z2197⟩,⟨(R u39 Z2795 39),(R (R Z6028 u64 64) u68 68),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z562 u76 76),Z3826,(R (R Z7150 u71 71) u104 104),(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),Z4715,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),(R Z5558 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2987,(R Z6372 u104 104),Z2987,Z2987⟩⟩,⟨⟨Z962,(R Z4249 u127 127),(R (R Z7514 u28 28) u104 104),Z962⟩,⟨(R Z1733 u42 42),Z5258,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2517 113),Z5674,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3099,Z6556,Z3099,Z3099⟩⟩,⟨⟨Z1167,Z4426,(R (R Z7704 u28 28) u64 64),Z1167⟩,⟨(R u109 Z1917 109),Z5364,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2662,(R Z5788 u127 127),Z2662,Z2662⟩,⟨Z3352,(R (R (R Z6723 u68 68) u70 70) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3656,(R (R (R Z6991 u28 28) u64 64) u70 70),(R u14 Z264 14)⟩,⟨Z1388,Z4597,Z7838,Z1388⟩,⟨Z2225,(R Z5498 u127 127),Z2225,Z2225⟩,⟨Z2841,(R (R Z6128 u28 28) u71 71),Z2841,Z2841⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3860,(R Z7216 u28 28),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1533 93),Z5197,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z5587,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3011,Z6412,Z3011,Z3011⟩⟩,⟨⟨Z999,Z4296,(R Z7542 u104 104),Z999⟩,⟨Z1789,Z5281,Z1789,Z1789⟩,⟨(R u113 Z2550 113),(R Z5706 u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3181 u64 64),Z6588,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u88 Z1231 88),Z4471,(R Z7724 u28 28),(R u88 Z1231 88)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5387,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2705,Z5854,Z2705,Z2705⟩,⟨Z3458,(R Z6772 u68 68),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3527,(R (R Z6832 u28 28) u68 68),(R u65 Z29 65)⟩,⟨(R u29 Z1266 29),Z4517,Z7748,(R u29 Z1266 29)⟩,⟨(R u39 Z2036 39),Z5425,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2755,(R (R Z5960 u68 68) u71 71),Z2755,Z2755⟩⟩,⟨⟨Z455,Z3733,(R Z7086 u71 71),Z455⟩,⟨Z1457,Z4674,Z1457,Z1457⟩,⟨(R u106 Z2269 106),Z5521,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2893,(R Z6204 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3938,(R Z7344 u28 28),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1604 u127 127),(R Z5221 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5622,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3051 u127 127),(R Z6500 u28 28),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u93 Z1070 93),Z4352,(R Z7584 u28 28),(R u93 Z1070 93)⟩,⟨Z1829,Z5316,Z1829,Z1829⟩,⟨(R u113 Z2602 113),Z5743,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3306,Z6634,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R Z6852 u68 68),(R u65 Z69 65)⟩,⟨(R Z1333 u28 28),Z4546,Z7783,(R Z1333 u28 28)⟩,⟨(R u106 Z2176 106),Z5450,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2781,(R Z6004 u68 68),Z2781,Z2781⟩⟩,⟨⟨Z524,Z3773,(R (R Z7129 u71 71) u104 104),Z524⟩,⟨(R u93 Z1486 93),Z4699,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5542,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z2969 u42 42),Z6278,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨Z932,Z4220,Z7379,Z932⟩,⟨(R u80 Z1651 80),Z5242,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2505 49),Z5657,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3087,(R (R Z6532 u28 28) u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u88 Z1122 88),Z4388,(R Z7622 u64 64),(R u88 Z1122 88)⟩,⟨Z1852,(R Z5339 u127 127),Z1852,Z1852⟩,⟨Z2645,Z5776,Z2645,Z2645⟩,⟨Z3323,(R Z6688 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R Z6876 u68 68),(R u65 Z129 65)⟩,⟨Z1358,Z4574,(R (R Z7811 u64 64) u104 104),Z1358⟩,⟨Z2205,Z5471,Z2205,Z2205⟩,⟨Z2802,(R (R Z6060 u28 28) u70 70),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z569 12),Z3832,(R (R Z7157 u64 64) u71 71),(R u12 Z569 12)⟩,⟨(R u29 Z1502 29),Z4722,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z5575,Z2329,Z2329⟩,⟨(R u106 Z2991 106),Z6382,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z971,Z4258,(R Z7518 u28 28),Z971⟩,⟨(R Z1737 u42 42),Z5264,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2522,(R Z5679 u127 127),Z2522,Z2522⟩,⟨Z3103,(R Z6567 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R Z1172 u24 24),Z4446,(R (R Z7708 u28 28) u104 104),(R Z1172 u24 24)⟩,⟨Z1936,Z5370,Z1936,Z1936⟩,⟨Z2669,(R Z5806 u127 127),Z2669,Z2669⟩,⟨Z3375,(R (R (R Z6737 u28 28) u68 68) u71 71),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z314,Z3677,(R Z7003 u70 70),Z314⟩,⟨Z1395,Z4602,Z7846,Z1395⟩,⟨Z2238,(R Z5502 u127 127),Z2238,Z2238⟩,⟨(R Z2861 u64 64),(R (R Z6138 u71 71) u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z3868,(R Z7243 u28 28),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5203,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z5598,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3017,(R Z6420 u104 104),Z3017,Z3017⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4304,Z7546,(R (R Z1015 u24 24) u28 28)⟩,⟨(R Z1812 u103 103),Z5298,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),Z5712,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3205,(R Z6600 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u88 Z1236 88),Z4490,(R Z7728 u28 28),(R u88 Z1236 88)⟩,⟨(R u39 Z1981 39),Z5404,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2719 113),Z5858,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3464,(R (R Z6798 u68 68) u104 104),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R (R Z6805 u64 64) u68 68),(R u1 Z8 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4498,Z7734,(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u39 Z1993 39),Z5410,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2737,Z5863,Z2737,Z2737⟩⟩,⟨⟨(R u39 Z319 39),Z3691,(R Z7017 u70 70),(R u39 Z319 39)⟩,⟨Z1409,Z4607,Z1409,Z1409⟩,⟨Z2247,(R Z5507 u127 127),Z2247,Z2247⟩,⟨Z2867,(R Z6154 u71 71),Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z3877,(R Z7266 u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1565 29),Z5208,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5605,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3029,Z6430,Z3029,Z3029⟩⟩,⟨⟨Z1024,Z4320,Z7553,Z1024⟩,⟨Z1818,Z5303,Z1818,Z1818⟩,⟨Z2575,Z5719,Z2575,Z2575⟩,⟨Z3228,(R Z6610 u104 104),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z35,Z3538,(R (R Z6837 u28 28) u68 68),Z35⟩,⟨(R u93 Z1287 93),Z4531,Z7761,(R u93 Z1287 93)⟩,⟨Z2047,(R Z5430 u127 127),Z2047,Z2047⟩,⟨Z2768,(R Z5978 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R u106 Z495 106),Z3756,(R Z7091 u71 71),(R u106 Z495 106)⟩,⟨(R Z1465 u76 76),Z4682,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2276,Z5528,Z2276,Z2276⟩,⟨(R u113 Z2921 113),Z6228,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z897,Z4202,Z7355,Z897⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5226,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2477 80),Z5643,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3066,(R Z6510 u28 28),Z3066,Z3066⟩⟩,⟨⟨(R u93 Z1088 93),Z4363,Z7601,(R u93 Z1088 93)⟩,⟨Z1834,Z5323,Z1834,Z1834⟩,⟨(R u113 Z2613 113),Z5748,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z3311 u127 127),Z6656,(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3594,(R (R Z6859 u68 68) u104 104),(R u1 Z89 1)⟩,⟨Z1345,(R Z4551 u127 127),(R Z7797 u104 104),Z1345⟩,⟨(R u106 Z2183 106),Z5458,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2786,(R Z6014 u68 68),Z2786,Z2786⟩⟩,⟨⟨Z555,Z3799,(R Z7141 u71 71),Z555⟩,⟨(R u93 Z1491 93),(R Z4706 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z5549,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u106 Z2978 106),Z6352,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z942,Z4236,(R Z7391 u64 64),Z942⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5247,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R Z5662 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3092,(R Z6540 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u88 Z1136 88),Z4406,(R (R Z7689 u28 28) u104 104),(R u88 Z1136 88)⟩,⟨(R Z1868 u68 68),Z5350,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2650,Z5781,Z2650,Z2650⟩,⟨Z3331,(R Z6698 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3641,(R (R (R Z6893 u70 70) u71 71) u104 104),(R u12 Z161 12)⟩,⟨Z1380,Z4580,(R Z7826 u64 64),Z1380⟩,⟨Z2214,Z5478,Z2214,Z2214⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6084 u70 70),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3848,(R (R Z7169 u64 64) u71 71),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1507 29),(R Z4730 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5580 u127 127),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3002,Z6392,Z3002,Z3002⟩⟩,⟨⟨Z984,Z4275,Z7532,Z984⟩,⟨(R u106 Z1753 106),Z5272,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2527 49),(R Z5697 u127 127),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6574,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u88 Z1181 88),Z4455,(R Z7715 u28 28),(R u88 Z1181 88)⟩,⟨Z1948,Z5378,Z1948,Z1948⟩,⟨Z2676,Z5811,Z2676,Z2676⟩,⟨Z3433,(R (R Z6742 u68 68) u71 71),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z6812 u68 68),(R u65 Z21 65)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z4508,(R Z7740 u64 64),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u39 Z1999 39),(R Z5414 u127 127),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2745,(R Z5868 u127 127),Z2745,Z2745⟩⟩,⟨⟨(R u1 Z408 1),Z3704,(R (R Z7033 u64 64) u70 70),(R u1 Z408 1)⟩,⟨Z1440,Z4612,Z1440,Z1440⟩,⟨(R u12 Z2251 12),Z5512,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u88 Z2873 88),(R (R Z6166 u64 64) u71 71),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z3881,Z7285,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1569 29),Z5212,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),Z5612,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3041,Z6440,Z3041,Z3041⟩⟩,⟨⟨(R u88 Z1033 88),Z4328,(R Z7560 u64 64),(R u88 Z1033 88)⟩,⟨Z1822,Z5307,Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z5723,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3235 u64 64),(R Z6620 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,(R Z6841 u68 68),(R u1 Z39 1)⟩,⟨Z1315,Z4535,(R Z7771 u104 104),Z1315⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5440,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2774,(R Z5990 u68 68),Z2774,Z2774⟩⟩,⟨⟨(R u12 Z513 12),Z3761,(R Z7101 u71 71),(R u12 Z513 12)⟩,⟨(R u29 Z1473 29),Z4687,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2285,Z5533,Z2285,Z2285⟩,⟨Z2946,(R Z6250 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z908,Z4210,(R Z7369 u64 64),Z908⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5232,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2492 49),Z5647,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6518 u28 28),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1105,(R Z4368 u127 127),(R Z7608 u104 104),Z1105⟩,⟨Z1838,Z5329,Z1838,Z1838⟩,⟨(R u113 Z2617 113),(R Z5752 u127 127),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R Z3315 u127 127),(R Z6672 u64 64),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R Z6865 u68 68),(R u1 Z99 1)⟩,⟨Z1349,Z4556,(R Z7801 u104 104),Z1349⟩,⟨(R u106 Z2187 106),Z5462,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2791,(R Z6022 u68 68),Z2791,Z2791⟩⟩,⟨⟨(R Z559 u76 76),Z3813,(R (R Z7146 u71 71) u104 104),(R Z559 u76 76)⟩,⟨(R u93 Z1495 93),Z4711,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),Z5555,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u106 Z2984 106),Z6366,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z957,Z4246,Z7496,Z957⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5254,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z5669,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3096,Z6550,Z3096,Z3096⟩⟩,⟨⟨Z1161,(R Z4418 u127 127),(R Z7698 u28 28),Z1161⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5357,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2654,(R Z5785 u127 127),Z2654,Z2654⟩,⟨Z3339,(R Z6712 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3649,(R (R Z6951 u70 70) u104 104),(R (R Z244 u70 70) u71 71)⟩,⟨(R Z1384 u28 28),(R Z4586 u127 127),Z7833,(R Z1384 u28 28)⟩,⟨Z2222,Z5495,Z2222,Z2222⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6114 u71 71),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3856,(R Z7204 u28 28),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z5194,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),Z5584,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3006,(R Z6400 u64 64),Z3006,Z3006⟩⟩,⟨⟨Z989,Z4280,(R Z7539 u104 104),Z989⟩,⟨Z1765,(R Z5276 u127 127),Z1765,Z1765⟩,⟨(R u49 Z2531 49),(R Z5701 u127 127),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3158,Z6582,Z3158,Z3158⟩⟩,⟨⟨(R u88 Z1228 88),(R Z4466 u127 127),(R Z7719 u28 28),(R u88 Z1228 88)⟩,⟨(R Z1971 u104 104),Z5384,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2680,(R Z5815 u127 127),Z2680,Z2680⟩,⟨Z3454,(R (R Z6753 u28 28) u68 68),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3508,(R (R Z6829 u28 28) u68 68),(R u65 Z25 65)⟩,⟨(R u29 Z1255 29),Z4514,(R Z7744 u104 104),(R u29 Z1255 29)⟩,⟨(R u39 Z2032 39),Z5419,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2751,(R Z5872 u127 127),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z434 65),Z3719,(R Z7064 u71 71),(R u65 Z434 65)⟩,⟨Z1448,(R Z4618 u127 127),Z1448,Z1448⟩,⟨(R u12 Z2261 12),Z5518,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u88 Z2881 88),Z6182,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3885,(R Z7312 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),Z5218,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2457 u16 16),Z5619,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3048 u127 127),(R Z6494 u28 28),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u29 Z1051 29),Z4347,(R Z7581 u28 28),(R u29 Z1051 29)⟩,⟨Z1826,(R Z5311 u127 127),Z1826,Z1826⟩,⟨(R u49 Z2589 49),Z5740,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3303,(R (R Z6628 u64 64) u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,(R (R Z6848 u68 68) u104 104),(R u1 Z43 1)⟩,⟨(R Z1328 u28 28),Z4540,Z7778,(R Z1328 u28 28)⟩,⟨(R u109 Z2128 109),Z5445,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2778,(R (R Z5998 u68 68) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z519 12),Z3765,(R (R Z7122 u28 28) u71 71),(R u12 Z519 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4694,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2299 45),Z5539,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2959,Z6270,Z2959,Z2959⟩⟩,⟨⟨Z929,Z4215,(R (R Z7376 u64 64) u104 104),Z929⟩,⟨(R u88 Z1647 88),Z5237,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2499 49),(R Z5652 u127 127),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3083,(R Z6526 u28 28),Z3083,Z3083⟩⟩,⟨⟨(R Z1118 u24 24),Z4380,(R Z7617 u64 64),(R Z1118 u24 24)⟩,⟨Z1843,Z5336,Z1843,Z1843⟩,⟨Z2640,(R Z5760 u127 127),Z2640,Z2640⟩,⟨Z3319,Z6682,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R Z6871 u68 68),(R u1 Z103 1)⟩,⟨Z1355,Z4569,(R (R Z7807 u64 64) u104 104),Z1355⟩,⟨Z2198,Z5468,Z2198,Z2198⟩,⟨Z2796,(R Z6036 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R Z563 u76 76),Z3827,(R (R (R Z7151 u64 64) u71 71) u104 104),(R Z563 u76 76)⟩,⟨(R u93 Z1499 93),Z4716,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z5572,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u106 Z2988 106),Z6374,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z967,(R Z4250 u127 127),(R Z7515 u28 28),Z967⟩,⟨(R Z1734 u42 42),Z5259,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2518 113),Z5675,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3100,Z6560,Z3100,Z3100⟩⟩,⟨⟨(R Z1169 u24 24),Z4427,(R (R Z7705 u28 28) u104 104),(R Z1169 u24 24)⟩,⟨(R Z1920 u103 103),Z5367,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2663,Z5803,Z2663,Z2663⟩,⟨Z3357,(R (R Z6725 u68 68) u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z3660,(R Z6994 u70 70),(R u14 Z265 14)⟩,⟨Z1391,Z4598,(R Z7839 u64 64),Z1391⟩,⟨Z2235,Z5499,Z2235,Z2235⟩,⟨Z2843,(R Z6132 u71 71),Z2843,Z2843⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3861,(R Z7238 u28 28),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1535 93),Z5198,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2382,Z5593,Z2382,Z2382⟩,⟨Z3012,Z6414,Z3012,Z3012⟩⟩,⟨⟨Z1005,Z4298,(R Z7543 u104 104),Z1005⟩,⟨Z1799,Z5282,Z1799,Z1799⟩,⟨(R u113 Z2551 113),(R Z5707 u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3182 u64 64),Z6592,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z4472,(R Z7725 u28 28),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z1975 u70 70),Z5388,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u113 Z2708 113),Z5855,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3460,(R Z6774 u68 68),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3528,(R (R Z6833 u28 28) u68 68),(R u65 Z30 65)⟩,⟨(R u29 Z1267 29),Z4518,Z7749,(R u29 Z1267 29)⟩,⟨(R u39 Z2038 39),Z5426,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2757,(R Z5962 u68 68),Z2757,Z2757⟩⟩,⟨⟨Z459,Z3735,(R (R Z7087 u71 71) u104 104),Z459⟩,⟨(R Z1460 u76 76),Z4675,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u106 Z2270 106),Z5522,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u49 Z2895 49),Z6206,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3963,(R (R Z7345 u28 28) u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z5222,Z1606,Z1606⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5624 u127 127),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3052,(R (R Z6502 u28 28) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u93 Z1076 93),Z4354,(R Z7585 u28 28),(R u93 Z1076 93)⟩,⟨Z1830,Z5317,Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z5744,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3307,Z6638,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R (R Z6855 u64 64) u68 68),(R u65 Z70 65)⟩,⟨Z1335,Z4547,Z7784,Z1335⟩,⟨(R u106 Z2177 106),Z5452,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2782,(R Z6006 u68 68),Z2782,Z2782⟩⟩,⟨⟨Z531,Z3774,(R Z7131 u71 71),Z531⟩,⟨(R u93 Z1487 93),Z4700,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z5545,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2970 u42 42),Z6282,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z933,Z4230,(R Z7387 u64 64),Z933⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5243,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2506 113),Z5658,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3088,Z6534,Z3088,Z3088⟩⟩,⟨⟨(R u88 Z1125 88),Z4399,Z7623,(R u88 Z1125 88)⟩,⟨Z1858,Z5341,Z1858,Z1858⟩,⟨Z2646,Z5777,Z2646,Z2646⟩,⟨Z3325,Z6690,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R (R Z6877 u64 64) u68 68),(R u65 Z130 65)⟩,⟨Z1359,Z4575,(R (R Z7814 u64 64) u104 104),Z1359⟩,⟨Z2209,(R Z5472 u127 127),Z2209,Z2209⟩,⟨(R u39 Z2803 39),(R Z6064 u70 70),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u12 Z574 12),Z3842,(R Z7159 u71 71),(R u12 Z574 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4723,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2331 45),(R Z5576 u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u106 Z2992 106),Z6384,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z979,Z4270,(R Z7520 u28 28),Z979⟩,⟨(R u106 Z1749 106),Z5265,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2523 49),Z5693,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3104,(R Z6568 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R Z1173 u24 24),Z4447,(R (R Z7709 u28 28) u104 104),(R Z1173 u24 24)⟩,⟨Z1937,(R Z5372 u127 127),Z1937,Z1937⟩,⟨Z2671,Z5807,Z2671,Z2671⟩,⟨Z3378,(R (R Z6738 u68 68) u71 71),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u39 Z315 39),Z3680,(R (R Z7009 u70 70) u104 104),(R u39 Z315 39)⟩,⟨Z1396,Z4603,(R Z7848 u64 64),Z1396⟩,⟨Z2239,Z5503,Z2239,Z2239⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6140 u71 71) u104 104),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z3873,(R Z7244 u28 28),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),Z5204,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),Z5599,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3018,Z6422,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z1016 88),Z4306,Z7547,(R u88 Z1016 88)⟩,⟨(R Z1813 u103 103),Z5299,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),Z5713,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3206,(R Z6602 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z4491,(R (R Z7729 u28 28) u64 64),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u39 Z1983 39),Z5406,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2720 113),(R Z5859 u127 127),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3465,(R Z6799 u68 68),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3493,(R (R Z6807 u28 28) u68 68),(R u1 Z11 1)⟩,⟨(R u88 Z1242 88),Z4502,Z7735,(R u88 Z1242 88)⟩,⟨(R u39 Z1995 39),(R Z5411 u127 127),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2738,Z5864,Z2738,Z2738⟩⟩,⟨⟨(R u39 Z320 39),Z3694,(R Z7018 u70 70),(R u39 Z320 39)⟩,⟨Z1410,Z4608,Z1410,Z1410⟩,⟨Z2248,(R Z5508 u127 127),Z2248,Z2248⟩,⟨Z2868,(R Z6156 u71 71),Z2868,Z2868⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z3878,(R Z7267 u104 104),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1566 29),Z5209,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5606,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3033,Z6432,Z3033,Z3033⟩⟩,⟨⟨(R u88 Z1026 88),Z4325,(R Z7556 u64 64),(R u88 Z1026 88)⟩,⟨Z1819,Z5304,Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z5720,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3232 u64 64),(R Z6612 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,(R (R (R Z6838 u28 28) u64 64) u68 68),(R u1 Z36 1)⟩,⟨(R u93 Z1293 93),Z4532,(R Z7765 u64 64),(R u93 Z1293 93)⟩,⟨(R Z2056 u8 8),Z5432,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2769,(R Z5980 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R u106 Z505 106),Z3758,(R (R Z7094 u64 64) u71 71),(R u106 Z505 106)⟩,⟨(R u29 Z1468 29),Z4683,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2279 106),Z5530,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u113 Z2927 113),(R Z6231 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z904,Z4203,(R Z7362 u104 104),Z904⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5229,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u80 Z2480 80),Z5644,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6512 u28 28),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z1091,Z4364,(R Z7605 u104 104),Z1091⟩,⟨Z1835,Z5324,Z1835,Z1835⟩,⟨(R u113 Z2614 113),(R Z5749 u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R Z3312 u127 127),Z6658,(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,(R (R (R Z6862 u64 64) u68 68) u104 104),(R u1 Z90 1)⟩,⟨Z1346,(R Z4552 u127 127),(R Z7798 u104 104),Z1346⟩,⟨(R u106 Z2184 106),Z5459,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2787,(R Z6016 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z556,Z3800,(R Z7143 u71 71),Z556⟩,⟨(R u93 Z1492 93),(R Z4707 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),(R Z5550 u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2979,(R Z6358 u28 28),Z2979,Z2979⟩⟩,⟨⟨Z943,Z4238,(R Z7490 u28 28),Z943⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5248,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z5666,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3093,Z6542,Z3093,Z3093⟩⟩,⟨⟨Z1139,Z4414,(R Z7690 u28 28),Z1139⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5351 u127 127),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2651,(R Z5782 u127 127),Z2651,Z2651⟩,⟨Z3333,(R Z6699 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3642,(R (R Z6894 u70 70) u71 71),(R Z164 u8 8)⟩,⟨(R Z1381 u28 28),Z4582,Z7827,(R Z1381 u28 28)⟩,⟨Z2215,Z5479,Z2215,Z2215⟩,⟨(R Z2835 u127 127),(R Z6088 u70 70),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3850,(R Z7177 u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z4731 u127 127),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5581,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3003,Z6394,Z3003,Z3003⟩⟩,⟨⟨Z985,Z4276,Z7533,Z985⟩,⟨(R u106 Z1755 106),Z5273,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2528 49),Z5698,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6576,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u88 Z1183 88),Z4462,(R Z7716 u28 28),(R u88 Z1183 88)⟩,⟨Z1949,Z5379,Z1949,Z1949⟩,⟨Z2677,Z5812,Z2677,Z2677⟩,⟨Z3434,(R (R Z6743 u68 68) u71 71),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R Z6813 u68 68),(R u65 Z22 65)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R Z4510 u127 127),(R Z7741 u104 104),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u39 Z2001 39),Z5415,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2748,Z5869,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z414 1),Z3706,(R Z7054 u71 71),(R u1 Z414 1)⟩,⟨Z1441,Z4614,Z1441,Z1441⟩,⟨(R u12 Z2252 12),Z5515,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u88 Z2875 88),(R (R Z6168 u64 64) u71 71),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z830,Z3882,(R Z7286 u64 64),Z830⟩,⟨(R u93 Z1580 93),Z5213,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),Z5613,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3045,Z6444,Z3045,Z3045⟩⟩,⟨⟨(R Z1039 u68 68),Z4332,(R Z7563 u64 64),(R Z1039 u68 68)⟩,⟨Z1823,Z5308,Z1823,Z1823⟩,⟨(R u49 Z2586 49),(R Z5724 u127 127),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3237,(R Z6624 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R Z6842 u68 68),(R u1 Z40 1)⟩,⟨Z1316,Z4536,(R (R Z7775 u64 64) u104 104),Z1316⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5441,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2775,(R Z5992 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R u12 Z516 12),Z3762,(R Z7103 u71 71),(R u12 Z516 12)⟩,⟨(R u29 Z1474 29),Z4688,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2293 u76 76),Z5536,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2947,(R Z6252 u28 28),Z2947,Z2947⟩⟩,⟨⟨Z920,Z4211,(R Z7370 u104 104),Z920⟩,⟨(R u88 Z1641 88),Z5233,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2493 49),Z5648,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3079,(R Z6520 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z1114,Z4377,(R (R Z7611 u64 64) u104 104),Z1114⟩,⟨Z1839,Z5330,Z1839,Z1839⟩,⟨Z2628,Z5755,Z2628,Z2628⟩,⟨Z3316,Z6674,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R (R Z6868 u64 64) u68 68),(R u1 Z100 1)⟩,⟨Z1350,Z4565,(R (R Z7802 u64 64) u104 104),Z1350⟩,⟨(R u106 Z2188 106),(R Z5463 u127 127),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2792,(R Z6024 u68 68),Z2792,Z2792⟩⟩,⟨⟨(R Z560 u76 76),Z3816,(R (R Z7147 u71 71) u104 104),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),Z4712,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z5556,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2985,Z6368,Z2985,Z2985⟩⟩,⟨⟨Z959,Z4247,(R Z7500 u64 64),Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5256,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z5670,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3097,Z6552,Z3097,Z3097⟩⟩,⟨⟨Z1164,(R Z4419 u127 127),(R Z7699 u28 28),Z1164⟩,⟨(R u109 Z1905 109),Z5358,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2659,Z5786,Z2659,Z2659⟩,⟨Z3341,(R (R (R Z6713 u68 68) u70 70) u71 71),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z3651,(R (R Z6963 u70 70) u104 104),(R u14 Z255 14)⟩,⟨(R Z1385 u28 28),(R Z4587 u127 127),Z7835,(R Z1385 u28 28)⟩,⟨Z2223,Z5496,Z2223,Z2223⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6120 u71 71),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3857,(R Z7207 u104 104),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),Z5195,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z5585 u127 127),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3007,(R Z6406 u28 28),Z3007,Z3007⟩⟩,⟨⟨Z992,Z4291,(R Z7540 u104 104),Z992⟩,⟨(R u39 Z1770 39),Z5279,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2532 49),Z5702,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3175,Z6584,Z3175,Z3175⟩⟩,⟨⟨(R u88 Z1229 88),(R Z4467 u127 127),(R (R Z7722 u28 28) u64 64),(R u88 Z1229 88)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5385,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2681,(R Z5816 u127 127),Z2681,Z2681⟩,⟨Z3455,(R Z6758 u68 68),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R (R Z6830 u28 28) u68 68),(R u65 Z26 65)⟩,⟨(R u29 Z1260 29),Z4515,(R Z7746 u104 104),(R u29 Z1260 29)⟩,⟨(R u39 Z2033 39),Z5420,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2752,(R (R Z5956 u68 68) u70 70),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z440 65),Z3722,(R Z7082 u71 71),(R u65 Z440 65)⟩,⟨Z1452,(R Z4619 u127 127),Z1452,Z1452⟩,⟨(R u12 Z2262 12),Z5519,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u88 Z2884 88),(R Z6190 u28 28),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3886,Z7315,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1591 93),Z5219,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5620,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3049,(R Z6496 u28 28),Z3049,Z3049⟩⟩,⟨⟨(R u29 Z1056 29),Z4349,(R Z7582 u28 28),(R u29 Z1056 29)⟩,⟨Z1827,(R Z5312 u127 127),Z1827,Z1827⟩,⟨(R u49 Z2590 49),Z5741,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3304,Z6630,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R Z6849 u68 68),(R u1 Z44 1)⟩,⟨(R Z1329 u28 28),Z4542,(R Z7781 u64 64),(R Z1329 u28 28)⟩,⟨(R u106 Z2164 106),Z5448,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2779,(R (R Z6000 u68 68) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z521 12),Z3767,(R (R (R Z7127 u28 28) u64 64) u71 71),(R u12 Z521 12)⟩,⟨(R u93 Z1484 93),Z4695,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2300 45),Z5540,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2961,Z6274,Z2961,Z2961⟩⟩,⟨⟨Z930,Z4216,Z7377,Z930⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5238,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2500 49),Z5653,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3085,(R Z6528 u28 28),Z3085,Z3085⟩⟩,⟨⟨(R Z1119 u24 24),Z4384,Z7618,(R Z1119 u24 24)⟩,⟨Z1846,Z5337,Z1846,Z1846⟩,⟨Z2642,Z5774,Z2642,Z2642⟩,⟨Z3320,Z6684,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R (R Z6873 u64 64) u68 68),(R u1 Z104 1)⟩,⟨Z1356,Z4571,(R Z7808 u104 104),Z1356⟩,⟨Z2199,Z5469,Z2199,Z2199⟩,⟨(R u39 Z2797 39),(R Z6052 u70 70),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z564,Z3829,(R Z7152 u71 71),Z564⟩,⟨Z1500,(R Z4718 u127 127),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z5573,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u106 Z2989 106),Z6378,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z969,(R Z4251 u127 127),(R Z7516 u28 28),Z969⟩,⟨Z1735,Z5262,Z1735,Z1735⟩,⟨(R u113 Z2519 113),Z5676,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3101,Z6564,Z3101,Z3101⟩⟩,⟨⟨(R Z1170 u24 24),Z4435,(R (R Z7706 u28 28) u104 104),(R Z1170 u24 24)⟩,⟨Z1924,Z5368,Z1924,Z1924⟩,⟨Z2665,Z5804,Z2665,Z2665⟩,⟨Z3359,(R (R Z6734 u68 68) u71 71),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3672,(R (R Z7000 u64 64) u70 70),(R u14 Z267 14)⟩,⟨Z1392,Z4599,Z7844,Z1392⟩,⟨Z2236,Z5500,Z2236,Z2236⟩,⟨Z2846,(R Z6134 u71 71),Z2846,Z2846⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3864,(R (R Z7240 u28 28) u104 104),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1552 u78 78),Z5199,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2383 45),Z5594,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3015,Z6416,Z3015,Z3015⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4300,(R Z7544 u104 104),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1800,Z5283,Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z5708,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3183,Z6596,Z3183,Z3183⟩⟩,⟨⟨(R u88 Z1234 88),Z4475,(R (R Z7726 u28 28) u64 64),(R u88 Z1234 88)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z5389 u127 127),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u113 Z2713 113),(R Z5856 u127 127),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3462,(R (R Z6795 u28 28) u68 68),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3531,(R (R Z6834 u28 28) u68 68),(R u65 Z31 65)⟩,⟨Z1278,Z4519,Z7750,Z1278⟩,⟨Z2041,Z5427,Z2041,Z2041⟩,⟨Z2759,(R Z5966 u68 68),Z2759,Z2759⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3737,(R Z7088 u71 71),(R u14 (R u12 Z460 12) 14)⟩,⟨(R Z1462 u76 76),Z4676,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u106 Z2271 106),Z5523,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u49 Z2901 49),Z6210,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4190,(R Z7346 u28 28),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5223,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u80 Z2468 80),Z5638,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3054,(R (R Z6504 u28 28) u104 104),Z3054,Z3054⟩⟩,⟨⟨(R u93 Z1077 93),Z4356,(R Z7586 u28 28),(R u93 Z1077 93)⟩,⟨Z1831,Z5318,Z1831,Z1831⟩,⟨(R u113 Z2604 113),Z5745,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3308,Z6648,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R (R Z6856 u68 68) u104 104),(R u65 Z71 65)⟩,⟨Z1336,Z4548,(R Z7786 u64 64),Z1336⟩,⟨(R u106 Z2178 106),(R Z5453 u127 127),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2783,(R Z6008 u68 68),Z2783,Z2783⟩⟩,⟨⟨Z550,Z3793,(R (R Z7137 u71 71) u104 104),Z550⟩,⟨(R u93 Z1488 93),Z4703,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z5546,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2972 u42 42),Z6286,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨Z934,Z4231,Z7388,Z934⟩,⟨Z1659,Z5244,Z1659,Z1659⟩,⟨(R u113 Z2507 113),Z5659,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3089,Z6536,Z3089,Z3089⟩⟩,⟨⟨Z1128,Z4402,Z7625,Z1128⟩,⟨(R Z1865 u104 104),Z5342,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2647,(R Z5778 u127 127),Z2647,Z2647⟩,⟨Z3326,Z6692,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3635,(R (R Z6880 u64 64) u68 68),(R (R Z139 u68 68) u71 71)⟩,⟨Z1360,Z4576,Z7819,Z1360⟩,⟨Z2210,Z5475,Z2210,Z2210⟩,⟨(R u39 Z2804 39),(R (R Z6072 u70 70) u104 104),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u12 Z580 12),Z3843,(R (R Z7162 u64 64) u71 71),(R u12 Z580 12)⟩,⟨(R u29 Z1504 29),Z4724,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),Z5577,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2994,Z6386,Z2994,Z2994⟩⟩,⟨⟨Z980,Z4271,(R (R Z7521 u28 28) u64 64),Z980⟩,⟨Z1750,Z5266,Z1750,Z1750⟩,⟨(R u49 Z2524 49),Z5694,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3105,(R Z6570 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u88 Z1175 88),Z4451,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u88 Z1175 88)⟩,⟨Z1940,Z5373,Z1940,Z1940⟩,⟨Z2673,Z5808,Z2673,Z2673⟩,⟨Z3382,(R (R Z6739 u68 68) u71 71),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u39 Z316 39),Z3682,(R (R Z7010 u70 70) u104 104),(R u39 Z316 39)⟩,⟨Z1406,Z4604,(R Z7850 u64 64),Z1406⟩,⟨Z2240,Z5504,Z2240,Z2240⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6146 u71 71),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z3874,(R Z7245 u28 28),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),Z5205,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5602,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3020,Z6424,Z3020,Z3020⟩⟩,⟨⟨Z1019,Z4308,Z7548,Z1019⟩,⟨(R Z1814 u103 103),Z5300,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),Z5714,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3207,(R Z6604 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u88 Z1238 88),Z4492,(R (R Z7731 u28 28) u64 64),(R u88 Z1238 88)⟩,⟨(R u39 Z1984 39),(R Z5407 u127 127),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2731,Z5860,Z2731,Z2731⟩,⟨Z3467,(R Z6800 u68 68),Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37085 ok37085)
