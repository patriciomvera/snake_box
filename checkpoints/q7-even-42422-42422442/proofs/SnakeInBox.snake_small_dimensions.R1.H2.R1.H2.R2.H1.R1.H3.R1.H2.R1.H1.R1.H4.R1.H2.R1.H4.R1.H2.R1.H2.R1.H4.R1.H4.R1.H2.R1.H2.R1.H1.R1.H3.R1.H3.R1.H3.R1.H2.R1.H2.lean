import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s33742 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 135250937036836) (lf 57349)) (node (lf 999903581552459918) (lf 15033720928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564843) (lf 7822203208151649861676) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 698136016963354636) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11208417415) (lf 3309923) (lf 8560181064089500958776) (lf 11208417415)) (node (lf 1400875) (lf 8264925050528321617936) (lf 1400875) (lf 1400875)) (node (lf 97926090784102505085681668) (lf 8264961095818015064110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257865) (lf 13959913552) (lf 15638257865) (lf 15638257865))) (node (node (lf 711647915559436422) (lf 878307490654584856) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189365777) (lf 6641611576436974796824) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114947140) (lf 139650057355316) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577896691) (lf 107761266884616) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650343447) (lf 819754099167117364) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 7084324430306089467934) (lf 1499191) (lf 1499191)) (node (lf 6510272585) (lf 1080987068756918336) (lf 6510272585) (lf 6510272585)) (node (lf 140204243271870) (lf 1062926486464200716) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1335431) (lf 3178809) (lf 127555160834096) (lf 1335431)) (node (lf 10773348927598900822020) (lf 1144030866671910996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685058221) (lf 7896026213243641315372) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 1071941932861472780) (lf 1876069) (lf 1876069))) (node (node (lf 10268778631) (lf 3252619) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416805) (lf 9371765723749927010320) (lf 59926672416805) (lf 59926672416805)) (node (lf 118210990497927) (lf 954858784151928878) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 1107975678689460260) (lf 1941613) (lf 1941613))) (node (node (lf 10035244958226898321416) (lf 774708756708950046) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12953460909) (lf 8264952076524132401176) (lf 12953460909) (lf 12953460909)) (node (lf 123159329702032) (lf 900819986133090358) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007221) (lf 1044909888931430408) (lf 2007221) (lf 2007221))) (node (node (lf 118208171532435) (lf 1144021519816441908) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 9371729702649489375262) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 1144046260170244168) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 9530507278) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 135253084520516) (lf 2483200005)) (node (lf 15503581351) (lf 7822104113566684741648) (lf 15503581351) (lf 15503581351)) (node (lf 12953575583) (lf 1080973873275011116) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 1098963530759962638) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3342721) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 116557896908816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259986953) (lf 9371909855430677545006) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648386740300103726) (lf 1107982275759226928) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 7674638247921714299016) (lf 878297596391964716) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12282405043) (lf 7896071238244798824472) (lf 12282405043) (lf 12282405043)) (node (lf 7852433477) (lf 139650191573046) (lf 7852433477) (lf 7852433477)) (node (lf 17114783927) (lf 90169349013516) (lf 17114783927) (lf 17114783927))) (node (node (lf 31337759285257) (lf 963875879145463872) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405154423445291032) (lf 105563719991326) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 761933) (lf 123159530176596) (lf 761933) (lf 761933)) (node (lf 3457297) (lf 127553281785876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 16375611508) (lf 1543577607)) (node (lf 12416589989) (lf 7084324422609508073488) (lf 12416589989) (lf 12416589989)) (node (lf 869299194305118384) (lf 9371900847131911159852) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257863) (lf 738675561106538518) (lf 15638257863) (lf 15638257863))) (node (node (lf 94567664820356) (lf 9664225296) (lf 94567664820356) (lf 94567664820356)) (node (lf 91277957943850287122169894) (lf 86871619387416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147913) (lf 109963242962996) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192107217) (lf 1044949473161969744) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5704458261) (lf 131952939393068) (lf 5704458261) (lf 5704458261)) (node (lf 93089501971846011145191444) (lf 117657945423896) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 954868679756578880) (lf 1761367) (lf 1761367)) (node (lf 16510681272) (lf 7305658327697637818380) (lf 16510681272) (lf 16510681272))) (node (node (lf 1269907) (lf 131954818703432) (lf 1269907) (lf 1269907)) (node (lf 1515701) (lf 117658348077086) (lf 1515701) (lf 1515701)) (node (lf 17114587295) (lf 107762542403652) (lf 17114587295) (lf 17114587295)) (node (lf 3473695) (lf 127553416003606) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 286727) (lf 3408175) (lf 107763280150566) (lf 286727)) (node (lf 352291) (lf 1966147) (lf 352291) (lf 352291)) (node (lf 1400987) (lf 9371729710346070769708) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 10403020812) (lf 1876163) (lf 1876163))) (node (node (lf 1122313) (lf 3260777) (lf 1044942874280263748) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 810727102864588816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111478853765) (lf 864786791067549742) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175145161) (lf 16510050422) (lf 16175145161) (lf 16175145161))) (node (node (lf 783713206178758790) (lf 10939990040) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1369129474381430800) (lf 95667712540696) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 100344827939109294114897932) (lf 9371900851529957670964) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16309182643) (lf 134149546344456) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 98961147322420) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508519) (lf 7822194193255813709854) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510256153) (lf 954873077803089992) (lf 6510256153) (lf 6510256153)) (node (lf 70927023611969) (lf 6493929531958414721038) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1597579) (lf 3391803) (lf 135251742343216) (lf 1597579)) (node (lf 12148056197) (lf 1144037459110920227) (lf 12148056197) (lf 12148056197)) (node (lf 4362592311) (lf 7379562415175108132908) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 698139315632504846) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (node (lf 90671650296583557193433100) (lf 8265006115321614434320) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 1144009971320061998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057873069) (lf 891803996086911014) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79724190736521) (lf 864780749256523806) (lf 79724190736521) (lf 79724190736521)) (node (lf 132504104607917) (lf 7379517368183718068248) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898621072) (lf 1080973873946099766) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16443547861) (lf 8707502790911056789516) (lf 16443547861) (lf 16443547861))) (node (node (lf 7895918115861830975622) (lf 954863187500105782) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505322647) (lf 98966650126366) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827019) (lf 1966156) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 6789194530728616263694) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 129755660517446) (lf 10000343173)) (node (lf 127005875364007) (lf 6420178585559972954128) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325175) (lf 963864884029259820) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 9933119508) (lf 7449944167) (lf 7449944167))) (node (node (lf 5167521805) (lf 878296495001272336) (lf 5167521805) (lf 5167521805)) (node (lf 8707709974640019669132) (lf 139647641436176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028805) (lf 100067638165556) (lf 7047028805) (lf 7047028805)) (node (lf 140203907735783) (lf 1071957876786708536) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1543675923) (lf 864785690951942188) (lf 1543675923) (lf 1543675923)) (node (lf 16308953267) (lf 109961363914776) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 9371900852629469298742) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310421719) (lf 107761535320076) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10330428896601853558792) (lf 131954280783936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416639157) (lf 9371810767442782191646) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 16107880534) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 7674674278363839266836) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 882796795020214310) (lf 2617368583)) (node (lf 15637880997) (lf 7822194185559232315408) (lf 15637880997) (lf 15637880997)) (node (lf 106115624272048) (lf 1080987067414741036) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040911015) (lf 891797948437413910) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603750411) (lf 963849490866397200) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524477583) (lf 9371657641756916432920) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035209) (lf 1080973873811882036) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057856721) (lf 1108013062084804712) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516071190675) (lf 819750800632234030) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 7896161310237346398232) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 116561118134336) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007723) (lf 7305703363693911605260) (lf 1007723) (lf 1007723))) (node (node (lf 156136825651220) (lf 1597516) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953526425) (lf 1080980469405351966) (lf 12953526425) (lf 12953526425)) (node (lf 123709958095056) (lf 10402988040) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195173) (lf 7674674279463350894614) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 129753513033766) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 17047249022) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 7822230229749414133804) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 792718755963994124) (lf 1892547) (lf 1892547))) (node (node (lf 9739988966106397196292) (lf 3211631) (lf 1044943973791891526) (lf 9739988966106397196292)) (node (lf 11745452171) (lf 1080962876279521296) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 8265006131814288850990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 747687708499165220) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 954846689523949592) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524526737) (lf 1080959578281459736) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750395921) (lf 9371954894725486215220) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724904574675183108148) (lf 7231952413996934955016) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118207768879251) (lf 954862087988478004) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 6715398556030482104350) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054145536024) (lf 123158724870216) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3162371) (lf 96766553096206) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3522875) (lf 114361557975096) (lf 1089541)) (node (lf 125906229502117) (lf 6346364587667236257808) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 7896071249239915102252) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 747682759824424974) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268844169) (lf 3383707) (lf 10268844169) (lf 10268844169)) (node (lf 90673421238057828838834188) (lf 109960827043856) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 4899528773) (lf 16107552814) (lf 4899528773) (lf 4899528773)) (node (lf 16175177901) (lf 1098969578946330662) (lf 16175177901) (lf 16175177901))) (node (node (lf 114908697059465) (lf 954849988058832926) (lf 114908697059465) (lf 114908697059465)) (node (lf 16174686353) (lf 7896026202248525037592) (lf 16174686353) (lf 16174686353)) (node (lf 14430150867) (lf 963870381587398710) (lf 14430150867) (lf 14430150867)) (node (lf 69826975260727) (lf 6789068428839538032652) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7896026205551422750854) (lf 900827140743299136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 7084369466302363254814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 131955623100492) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 7674521155976508391444) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 129756331606096) (lf 11074117765)) (node (lf 11208532105) (lf 86871082516496) (lf 11208532105) (lf 11208532105)) (node (lf 9371810785588483047582) (lf 116559775957036) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7986864231) (lf 828747553519894548) (lf 7986864231) (lf 7986864231))) (node (node (lf 81000834017446539126980612) (lf 819744752043212816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060971) (lf 9371954874934276915216) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436416009) (lf 1080963978207084596) (lf 5436416009) (lf 5436416009)) (node (lf 140203773452463) (lf 1071964473856475204) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 900827139401121836) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 9371846792941266337816) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 1080987068085829686) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896681) (lf 129751768203276) (lf 16577896681) (lf 16577896681))) (node (node (lf 101715094446217) (lf 109956263641155) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526455) (lf 1080973872335487006) (lf 12953526455) (lf 12953526455)) (node (lf 8523604055) (lf 17047617662) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 8560181044298291658772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 8560181059691454447664) (lf 4765048839)) (node (lf 15637815433) (lf 6641611572038928285712) (lf 15637815433) (lf 15637815433)) (node (lf 614467) (lf 7822230230848925761582) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 11007123492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365067) (lf 1143993478645571600) (lf 87420906365067) (lf 87420906365067)) (node (lf 7010555477762724118670) (lf 7084324427007554584600) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044945627757707400) (lf 963869282075770932) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1085498367919587536) (lf 81372987424776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117110136316053) (lf 95668450983982) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460757) (lf 1080981568514342936) (lf 134702859460757) (lf 134702859460757)) (node (lf 999917328870719638) (lf 139650862661696) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 15839494332) (lf 7305793435686459179020) (lf 15839494332) (lf 15839494332))) (node (node (lf 1288063580368977934) (lf 16106750019) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 516139) (lf 9371909846634584522782) (lf 516139) (lf 516139)) (node (lf 15101313232) (lf 882790748243132424) (lf 15101313232) (lf 15101313232)) (node (lf 3326245) (lf 91270471270436) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 101166881374256) (lf 1335429)) (node (lf 55528894341157) (lf 131955623100483) (lf 55528894341157) (lf 55528894341157)) (node (lf 499757) (lf 7084369473998944649260) (lf 499757) (lf 499757)) (node (lf 1925283) (lf 891797947766325260) (lf 1925283) (lf 1925283))) (node (node (lf 9740205143287027277830) (lf 3482023) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131661) (lf 100065222246416) (lf 26941055131661) (lf 26941055131661)) (node (lf 12027736542807803314182) (lf 7896107279136445759534) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726059) (lf 891802896575283236) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 131954482806808) (lf 26939175837705) (lf 26939175837705)) (node (lf 16174686383) (lf 7379508360984463310872) (lf 16174686383) (lf 16174686383)) (node (lf 123709085524113) (lf 7896071254737473241142) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662549) (lf 828737106817253384) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615582834823) (lf 1008905283517022260) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730988573316399126) (lf 7822203200455068467230) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1007709) (lf 1080980472223924296) (lf 1007709) (lf 1007709)) (node (lf 3227907) (lf 127552879132686) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 108864805060676) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 7084234350616960499728) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8523341871) (lf 900814488574951468) (lf 8523341871) (lf 8523341871)) (node (lf 15638241477) (lf 891797947900542990) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379382255801213173892) (lf 3539327) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577765) (lf 954842291477512208) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874311) (lf 1080980470479093806) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438324271) (lf 936845489918836784) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 114910844559501) (lf 131952335372318) (lf 114910844559501) (lf 114910844559501)) (node (lf 3691421747) (lf 7379562404179991855128) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 116560447045686) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 666609719254876172) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910037) (lf 12886237248) (lf 1677910037) (lf 1677910037)) (node (lf 35737953558581) (lf 8264961087021922041886) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 131956428505164) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 101165002326036) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3539277) (lf 135255768875116) (lf 13221798021)) (node (lf 15637815463) (lf 9371657637358869921808) (lf 15637815463) (lf 15637815463)) (node (lf 11806492703664705601592) (lf 139649520484396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986798631) (lf 1044920335634071572) (lf 7986798631) (lf 7986798631))) (node (node (lf 79174300680324) (lf 900827137522073616) (lf 79174300680324) (lf 79174300680324)) (node (lf 25841409253391) (lf 6641539518842936737816) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 7822284277342989189172) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144046262788374702) (lf 936857584546742342) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 1008889885857775640) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 7822320312737077985344) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16510779624) (lf 9396289548) (lf 16510779624) (lf 16510779624))) (node (node (lf 828746454143238280) (lf 13423370312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 1008893184392658974) (lf 12953526453) (lf 12953526453)) (node (lf 17114603743) (lf 1144046260975550548) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 101165136543766) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 7674728341350577111096) (lf 13355786375)) (node (lf 1044931881714614408) (lf 783705505100316688) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663171) (lf 819750794793762862) (lf 1663171) (lf 1663171)) (node (lf 1621353597059760200) (lf 12349300792) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96217938927759) (lf 810737553325326360) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 7895981166252251250712) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551710789) (lf 116560312827956) (lf 59928551710789) (lf 59928551710789)) (node (lf 1085498367650955440) (lf 675614719486377992) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7822230218758660702340) (lf 954858789453594670) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 1144046256949018648) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 9371900858127027437632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186634616894) (lf 882782501369053196) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218043535) (lf 14228676692) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548467) (lf 6715398563727063498796) (lf 1548467) (lf 1548467)) (node (lf 827427) (lf 1071941932593037320) (lf 827427) (lf 827427)) (node (lf 3309863) (lf 108862657576996) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3457325) (lf 11006902308) (lf 90117)) (node (lf 8191210140077751713934) (lf 15033172035) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564827) (lf 7895990184446622285868) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 698139315498287116) (lf 1892581) (lf 1892581))) (node (node (lf 13355901063) (lf 3178857) (lf 891820486949388356) (lf 13355901063)) (node (lf 3154485291) (lf 1080959577744588816) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 1080963977804431406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908967) (lf 15570526312) (lf 1908967) (lf 1908967))) (node (node (lf 783705509597364358) (lf 89620398833688) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416622097) (lf 6715398552731947221016) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344237589254090412032012) (lf 7896161325630509187124) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443662547) (lf 108860778528776) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836387863) (lf 864790088998453300) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772796967) (lf 7379472335485979164702) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510272537) (lf 9371954901322555981888) (lf 6510272537) (lf 6510272537)) (node (lf 140204243140798) (lf 81373390077966) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1597575) (lf 3211577) (lf 129754184122416) (lf 1597575)) (node (lf 12148121765) (lf 131955757334595) (lf 12148121765) (lf 12148121765)) (node (lf 1548469) (lf 8264961094718503436332) (lf 1548469) (lf 1548469)) (node (lf 7315726437) (lf 1098963530625744908) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004103) (lf 3277175) (lf 13490004103) (lf 13490004103)) (node (lf 59926672416781) (lf 864770298393133072) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575462789314) (lf 963865983540887598) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 59930564993069) (lf 90170356400164) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10035389090457605750796) (lf 810737553727979550) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879686289) (lf 1080962876816392216) (lf 11879686289) (lf 11879686289)) (node (lf 131955422724240) (lf 109963377180726) (lf 131955422724240) (lf 131955422724240)) (node (lf 16443547861) (lf 1098953084459974664) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615985488007) (lf 864791194952532022) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418983) (lf 7084360459103108497438) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810635) (lf 14227767372) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 6125057700878335901710) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 13154385988) (lf 4630683653)) (node (lf 15503646887) (lf 1080947483116503056) (lf 15503646887) (lf 15503646887)) (node (lf 17114341567) (lf 9371846803936382615596) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 1107970730014720014) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 684626312694005776) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 117657408552976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436416069) (lf 1080987067548958766) (lf 5436416069) (lf 5436416069)) (node (lf 1648386740300070958) (lf 882806692436803640) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 936845489248256140) (lf 810742501865848876) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12148170899) (lf 8265006119719660945432) (lf 12148170899) (lf 12148170899)) (node (lf 5704818709) (lf 7896161326730020814902) (lf 5704818709) (lf 5704818709)) (node (lf 16577781975) (lf 91268860657676) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893641) (lf 1008911880586788928) (lf 1677893641) (lf 1677893641)) (node (lf 1405158271937331224) (lf 7822284265248361283614) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15101305045) (lf 16107864148) (lf 15101305045) (lf 15101305045)) (node (lf 3522833) (lf 134150351650836) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 16509829238) (lf 2617319431)) (node (lf 11879620745) (lf 7379472327789397770256) (lf 11879620745) (lf 11879620745)) (node (lf 869299194305118384) (lf 8265105209906579554348) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257831) (lf 747682760361295894) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 13087408144) (lf 1171471) (lf 1171471)) (node (lf 91277957880799342247591950) (lf 7822131139562495524888) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107132035269) (lf 7822320306140008218676) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507192107185) (lf 1071971070926241872) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801155093) (lf 1144008874291871788) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 123155503644696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7986667591) (lf 1008911876090331200) (lf 7986667591) (lf 7986667591)) (node (lf 16376463544) (lf 8707610877302113878028) (lf 16376463544) (lf 16376463544))) (node (node (lf 1269899) (lf 1144024264971190339) (lf 1269899) (lf 1269899)) (node (lf 12416622745) (lf 123155906297886) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 698134917183275016) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 134150485868566) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548871) (lf 3457327) (lf 108862791794726) (lf 548871)) (node (lf 417827) (lf 1966275) (lf 417827) (lf 417827)) (node (lf 855787295240175770) (lf 7084360466799689891884) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1876131) (lf 9396248588) (lf 1876131) (lf 1876131))) (node (node (lf 13745036271623) (lf 3309929) (lf 1098986069808808004) (lf 13745036271623)) (node (lf 11745468587) (lf 98965710602256) (lf 11745468587) (lf 11745468587)) (node (lf 1026937276696404162) (lf 105564793733166) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1974505) (lf 16509788278) (lf 1974505) (lf 1974505))) (node (node (lf 1187857) (lf 10201096216) (lf 1187857) (lf 1187857)) (node (lf 1369129474381414416) (lf 7822203197156533583896) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1712209) (lf 8265105214304626065460) (lf 1712209) (lf 1712209)) (node (lf 1108019665060905138) (lf 135249057988616) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 84023517546404981246148614) (lf 12080930868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 7895981169550786134046) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704851481) (lf 131954817728584) (lf 5704851481) (lf 5704851481)) (node (lf 211114890608736) (lf 675618018021261326) (lf 211114890608736) (lf 211114890608736)))) (node (node (node (lf 1335443) (lf 3440955) (lf 11812208688) (lf 1335443)) (node (lf 15369412773) (lf 1144037459110920259) (lf 15369412773) (lf 15369412773)) (node (lf 4362592303) (lf 864785691555921964) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 698140415144149006) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268778629) (lf 3219847) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238059478307651620) (lf 1080969473349386256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575395639430) (lf 116559910174766) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726061) (lf 936839992360697894) (lf 15906726061) (lf 15906726061))) (node (node (lf 97316511015053) (lf 900806791725080606) (lf 97316511015053) (lf 97316511015053)) (node (lf 132503030833297) (lf 819738700165857304) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 9371846809433940754486) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 81373255860236) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026205551489900690) (lf 954863182198366262) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 7822230222052832739358) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 17046683724) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 882783600880680974) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 135253218738246) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 7084261372214724771856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819226783) (lf 1008900880974053420) (lf 12819226783) (lf 12819226783)) (node (lf 7986815079) (lf 738675560972320788) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217707533) (lf 783715955024183312) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488437388) (lf 8265096187314162008080) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4899512329) (lf 7822239241346715402292) (lf 4899512329) (lf 4899512329)) (node (lf 132507192058031) (lf 891820488761327684) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10134659219) (lf 878307491996762156) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 7822320290746845429784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319301) (lf 8265105215404137693238) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310323415) (lf 108861046964236) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 84122774184073) (lf 1144019869408149568) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 900806791993557022) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338135) (lf 139652339056726) (lf 6510338135) (lf 6510338135)) (node (lf 3408153) (lf 828743703887020052) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 7305793455477668479024) (lf 4764852231)) (node (lf 15637717129) (lf 8264916043329066860560) (lf 15637717129) (lf 15637717129)) (node (lf 106115490054320) (lf 9371954890327439704108) (lf 106115490054320) (lf 106115490054320)) (node (lf 16577781959) (lf 936833944711200790) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603750407) (lf 131952335257616) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403519221927) (lf 6420241640352802766872) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249747652) (lf 9371846808334429126708) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057856689) (lf 5460866824533992112136) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117108257235091) (lf 864786796906020910) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973625493) (lf 8265096191712208519192) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 117660629778496) (lf 122609976533143) (lf 122609976533143)) (node (lf 16376496348) (lf 7674638245168773726220) (lf 16376496348) (lf 16376496348))) (node (node (lf 156136825651212) (lf 116559171977292) (lf 156136825651212) (lf 156136825651212)) (node (lf 1515673) (lf 9371900839435329765406) (lf 1515673) (lf 1515673)) (node (lf 123709958095056) (lf 738675560167014408) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227941) (lf 882787998927192086) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 130853024677926) (lf 1106053)) (node (lf 1466531) (lf 963886874261880899) (lf 1466531) (lf 1466531)) (node (lf 532541) (lf 8264952087519248678956) (lf 532541) (lf 532541)) (node (lf 1892515) (lf 792710508485935116) (lf 1892515) (lf 1892515))) (node (node (lf 79791760533807327459983364) (lf 3260783) (lf 1098987169320435782) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 9371756716550672252944) (lf 15772016811) (lf 15772016811)) (node (lf 1026937276495052932) (lf 1080969475362652206) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960523) (lf 792723704772952100) (lf 7449960523) (lf 7449960523))) (node (node (lf 26939175854089) (lf 963853888912908312) (lf 26939175854089) (lf 26939175854089)) (node (lf 132503030849709) (lf 9371729699350954491928) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750363153) (lf 864791189114060854) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007283) (lf 7305739390291907379208) (lf 2007283) (lf 2007283))) (node (node (lf 87421443301511) (lf 954862082686738484) (lf 87421443301511) (lf 87421443301511)) (node (lf 93694038668630720082395158) (lf 7084333437505344225310) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549291054011318296) (lf 16107765832) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3187075) (lf 107761669537806) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3350935) (lf 127555697705016) (lf 872488965)) (node (lf 8412526040113556504708) (lf 6420151563962208682000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 8265006130714777223212) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 792718756098211854) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187435657) (lf 3408255) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307602444) (lf 7896107262643771342864) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 139649654702126) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 1107976778201088038) (lf 15906676909) (lf 15906676909))) (node (node (lf 114910844559503) (lf 963859941058854942) (lf 114910844559503) (lf 114910844559503)) (node (lf 132504104607889) (lf 8264961083723387158552) (lf 132504104607889) (lf 132504104607889)) (node (lf 16309199059) (lf 1008906378532192310) (lf 16309199059) (lf 16309199059)) (node (lf 69826975031351) (lf 7231790286609372577804) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1253401) (lf 105558217089088) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 7379517371482252951582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920077649821850) (lf 1144030862041055308) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3326217) (lf 90169885884436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 135253889826896) (lf 13221601413)) (node (lf 15637733541) (lf 7822131135164449013776) (lf 15637733541) (lf 15637733541)) (node (lf 1581121) (lf 117659287601196) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 882790749048438804) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 864780748316999696) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 1144046256412147728) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 7379562419573154644020) (lf 57729796874249) (lf 57729796874249)) (node (lf 1144046262788374758) (lf 1098986071620747332) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14161207443) (lf 94568939356204) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 10201169944) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 9371954895824997842998) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896633) (lf 130851279847436) (lf 16577896633) (lf 16577896633))) (node (node (lf 828746454143238280) (lf 109964249628744) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 10603823134) (lf 12416639129) (lf 12416639129)) (node (lf 6376054815) (lf 1080981572540874836) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 90170020102166) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 891809491833110576) (lf 9597689991)) (node (lf 15637880969) (lf 6715398548333900709904) (lf 15637880969) (lf 15637880969)) (node (lf 680003) (lf 7896017207143898185774) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 11141341222) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387275) (lf 734173610880778264) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651750) (lf 774702703892070424) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044949476249747592) (lf 1008905279020564532) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1085498367919587504) (lf 7674512142180183867400) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 810731505810817156) (lf 107214061273134) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 9371909843336049639448) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 7896161332227578953792) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 134156258083004) (lf 7674728317161321299980) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1288081172555022350) (lf 139648916504652) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 417835) (lf 1080987066475216926) (lf 417835) (lf 417835)) (node (lf 15101296848) (lf 891797947497889800) (lf 15101296848) (lf 15101296848)) (node (lf 3162407) (lf 96768029491236) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 107763951239216) (lf 1597573)) (node (lf 10773132750418740527108) (lf 131955624009812) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559221) (lf 819749695282135084) (lf 12953559221) (lf 12953559221)) (node (lf 1990851) (lf 936833944040112140) (lf 1990851) (lf 1990851))) (node (node (lf 9740205143287027277828) (lf 3539315) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 24741897609229) (lf 7822239221555506102288) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821732469624815622) (lf 1080973873409228846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 1044925283906158628) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 1144003925751349272) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751783057) (lf 810731500911099928) (lf 106114751783057) (lf 106114751783057)) (node (lf 132505178546321) (lf 8265006136212335362102) (lf 132505178546321) (lf 132505178546321)) (node (lf 16443662517) (lf 882780302345797640) (lf 16443662517) (lf 16443662517))) (node (node (lf 118207768879239) (lf 131953475477556) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015777091751) (lf 7895990176750040891422) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007711) (lf 9371900862525073948744) (lf 1007711) (lf 1007711)) (node (lf 3260675) (lf 129751902421006) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 114362363281476) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 7379382255796850196496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523341855) (lf 109962706092076) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 936833944174329870) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 3178881) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 1008885487811264528) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120453641) (lf 9371900848231422787630) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291503) (lf 1044931880975925296) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 114910844559497) (lf 1144003926154002462) (lf 114910844559497) (lf 114910844559497)) (node (lf 3557187603) (lf 864774696439644184) (lf 3557187603) (lf 3557187603)) (node (lf 8929188018558074372242) (lf 117659958689846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 82472767504396) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301641) (lf 12885450816) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 1080963976730689566) (lf 31339772813337) (lf 31339772813337)) (node (lf 794717) (lf 1144037459110920268) (lf 794717) (lf 794717)) (node (lf 3244303) (lf 107762072190996) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 15838740588) (lf 7231862348606289805445)) (node (lf 12416508041) (lf 6420241635954756255760) (lf 12416508041) (lf 12416508041)) (node (lf 11806492703664705601584) (lf 7896161321232462676012) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 6912794663) (lf 1071941933398343700) (lf 6912794663) (lf 6912794663))) (node (node (lf 774698310208405636) (lf 79169937760272) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770711055) (lf 6715326495137909162008) (lf 34637770711055) (lf 34637770711055)) (node (lf 110514274869385) (lf 7896071253637961613364) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144046262788341934) (lf 1044943975603830854) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3556941843) (lf 954857689941966892) (lf 3556941843) (lf 3556941843)) (node (lf 64325255864357) (lf 131951596503064) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 8265042170506912530496) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135256306679992) (lf 7305649320498383061004) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 101165338640520) (lf 954873083104755784) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115288703129) (lf 131951999156254) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321375) (lf 1080987070233313366) (lf 15101321375) (lf 15101321375)) (node (lf 3359007) (lf 107762206408726) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 8560172056890246201400) (lf 10134610055)) (node (lf 1044936279761125512) (lf 95667175669776) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1728707) (lf 100067235512366) (lf 1728707) (lf 1728707)) (node (lf 197919140266056) (lf 12349038648) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 96217938911371) (lf 810731500307120152) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 8264916047727113371672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 117659824472116) (lf 59928820162629) (lf 59928820162629)) (node (lf 1085497268139327664) (lf 90169080578056) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 954862087049461892) (lf 1008913530592428078) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 6420241643651337650206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510272597) (lf 8265105220901695832128) (lf 6510272597) (lf 6510272597)) (node (lf 115457138711704186097745982) (lf 8707754992490189996044) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 855771350710796430) (lf 14362632278) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548459) (lf 7084333445201925619756) (lf 1548459) (lf 1548459)) (node (lf 876647) (lf 1098963530357309448) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 114360215797796) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 96768163708966) (lf 155653)) (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 8264925065921484406828) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 666609718919331852) (lf 1925349) (lf 1925349))) (node (node (lf 13356032135) (lf 3211625) (lf 8707800059272789360708) (lf 13356032135)) (node (lf 3020251147) (lf 9371729694952907980816) (lf 3020251147) (lf 3020251147)) (node (lf 97926681115941660810297348) (lf 9371765740242601426990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145189) (lf 15838961772) (lf 16175145189) (lf 16175145189))) (node (node (lf 783713206245908618) (lf 83567984533528) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 35737416605713) (lf 7084333434206809341976) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827885064449117683724) (lf 8265096207105371308084) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443662515) (lf 114358336749576) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447000599) (lf 98961147199523) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508531) (lf 774706002426953758) (lf 65424767508531) (lf 65424767508531)) (node (lf 5839069209) (lf 1144046259633373248) (lf 5839069209) (lf 5839069209)) (node (lf 140203706269886) (lf 6493920524759159963662) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1204363) (lf 3277113) (lf 130853695766576) (lf 1204363)) (node (lf 11611185285) (lf 1144031961552699459) (lf 11611185285) (lf 11611185285)) (node (lf 1548461) (lf 1080963977670213676) (lf 1548461) (lf 1548461)) (node (lf 7852597349) (lf 1107970729880502284) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432581) (lf 3342711) (lf 84122371432581) (lf 84122371432581)) (node (lf 59927477723173) (lf 105562780467216) (lf 59927477723173) (lf 59927477723173)) (node (lf 963880284776317062) (lf 1008901980485681198) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 59930162339885) (lf 792724804284579878) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10035389090457605750792) (lf 819744752982736926) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16174686381) (lf 9371756720948718764056) (lf 16174686381) (lf 16174686381)) (node (lf 131956429430928) (lf 7896107283534492270646) (lf 131956429430928) (lf 131956429430928)) (node (lf 16443547829) (lf 78074720927756) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782210711) (lf 100066497495094) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418967) (lf 7379508364282998194206) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810587) (lf 14362001484) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 6493992582353198022670) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 114362497499206) (lf 4630814725)) (node (lf 15503515783) (lf 9371630615761105649680) (lf 15503515783) (lf 15503515783)) (node (lf 12819292335) (lf 11543347244) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 698140415546802196) (lf 15369543845) (lf 15369543845))) (node (node (lf 3020005387) (lf 878285499884830736) (lf 3020005387) (lf 3020005387)) (node (lf 8707655931444491223180) (lf 123154966773776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874309) (lf 9371954891426951331886) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203907735787) (lf 891813891691561016) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 936845489248256136) (lf 819749701120606252) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16308936883) (lf 1080969473886257176) (lf 16308936883) (lf 16308936883)) (node (lf 7852433429) (lf 8265096208204882935862) (lf 7852433429) (lf 7852433429)) (node (lf 16577781943) (lf 96766418878476) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410069) (lf 1008911876090257472) (lf 3825410069) (lf 3825410069)) (node (lf 1405158271937314840) (lf 8265006123018195828766) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1843421) (lf 139652204838996) (lf 1843421) (lf 1843421)) (node (lf 3162391) (lf 135249863294996) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764803079) (lf 3211609) (lf 882795695508586532) (lf 4764803079)) (node (lf 15637815461) (lf 774698305845559312) (lf 15637815461) (lf 15637815461)) (node (lf 106115624304824) (lf 1080981569856520236) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577847527) (lf 792718756635082774) (lf 16577847527) (lf 16577847527))) (node (node (lf 25839664226311) (lf 954852740864573456) (lf 25839664226311) (lf 25839664226311)) (node (lf 91277957943850287122169870) (lf 7895918115857467949080) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455598217) (lf 7896107282434980642868) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192074449) (lf 1071984265065775208) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3556941829) (lf 1144008871808360492) (lf 3556941829) (lf 3556941829)) (node (lf 93091568025198314593337364) (lf 16107372568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839052823) (lf 131954280857664) (lf 5839052823) (lf 5839052823)) (node (lf 1040507) (lf 747674512547692556) (lf 1040507) (lf 1040507))) (node (node (lf 156134677839884) (lf 1335372) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953526425) (lf 16107421726) (lf 12953526425) (lf 12953526425)) (node (lf 8657838161) (lf 698136016694919176) (lf 8657838161) (lf 8657838161)) (node (lf 3522847) (lf 135249997512726) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 114360350015526) (lf 155659)) (node (lf 1351843) (lf 17046986878) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 810742496027377708) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 738675560435449868) (lf 1925351) (lf 1925351))) (node (node (lf 40133315338247) (lf 3342697) (lf 8707800060372300988486) (lf 40133315338247)) (node (lf 11611234443) (lf 7822230214356251344912) (lf 11611234443) (lf 11611234443)) (node (lf 954873085387358340) (lf 7822284274044454305838) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16175145161) (lf 1269888) (lf 16175145161) (lf 16175145161))) (node (node (lf 9346855575561) (lf 13087473688) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702701) (lf 7895990173451506008088) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 9371909858729212428340) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 9127854088) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301523) (lf 12080144436) (lf 87421443301523) (lf 87421443301523)) (node (lf 30239992635415) (lf 8264916051025648255006) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510157849) (lf 116561655005256) (lf 6510157849) (lf 6510157849)) (node (lf 211114890608704) (lf 90169483231246) (lf 211114890608704) (lf 211114890608704)))) (node (node (node (lf 1597587) (lf 3473723) (lf 107764488110136) (lf 1597587)) (node (lf 15369281669) (lf 139654083887171) (lf 15369281669) (lf 15369281669)) (node (lf 4362592287) (lf 105564659515436) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 10403037198) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 90673421184014633310388236) (lf 9371810759746200797200) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 117659421818926) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 1044926383417786406) (lf 16175177957) (lf 16175177957))) (node (node (lf 114908697059469) (lf 10940039198) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953460881) (lf 100065759117336) (lf 12953460881) (lf 12953460881)) (node (lf 5839167571) (lf 12214435894) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 6051198665889813790732) (lf 16443416757) (lf 16443416757))) (node (node (lf 7896026202252887867526) (lf 963870381587324982) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 8264952079822667284510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 963886874261880908) (lf 1728715) (lf 1728715)) (node (lf 3227913) (lf 891790800135438350) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13288603718) (lf 13221568645)) (node (lf 11879637157) (lf 7379409277394614468624) (lf 11879637157) (lf 11879637157)) (node (lf 17114325167) (lf 131952938680364) (lf 17114325167) (lf 17114325167)) (node (lf 7047274567) (lf 747682760227078164) (lf 7047274567) (lf 7047274567))) (node (node (lf 3020005381) (lf 878297594512916496) (lf 3020005381) (lf 3020005381)) (node (lf 1433647) (lf 1080980468465827856) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 7896026217641687826484) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203907735727) (lf 936856485035114564) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013707411) (lf 900814494413422636) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 7896107267041817853976) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 1080981570527608886) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310192311) (lf 114358605185036) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 101715094462613) (lf 1144019866924638272) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 109961766567966) (lf 12416639157) (lf 12416639157)) (node (lf 8523620447) (lf 16107962464) (lf 8523620447) (lf 8523620447)) (node (lf 3424537) (lf 7305793440084505690132) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3473755) (lf 8560172052492199690288) (lf 2617434119)) (node (lf 12416589961) (lf 1080958478232944656) (lf 12416589961) (lf 12416589961)) (node (lf 565315) (lf 1144046258291195948) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1044920335768289302) (lf 16577781927) (lf 16577781927))) (node (node (lf 81604190059559036492267526) (lf 131951059558416) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 6641602569237720039448) (lf 131403519221903) (lf 131403519221903)) (node (lf 936859236700815496) (lf 12080218164) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057660081) (lf 76974940848136) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516071190661) (lf 900815593925050414) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 1080980469002698776) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 123158187999296) (lf 135804116066455) (lf 135804116066455)) (node (lf 16376496316) (lf 8560081960708442816524) (lf 16376496316) (lf 16376496316))) (node (node (lf 1279072875734794252) (lf 116553870311491) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 516157) (lf 8265105202209998159902) (lf 516157) (lf 516157)) (node (lf 15101313244) (lf 747682759421771784) (lf 15101313244) (lf 15101313244)) (node (lf 3260709) (lf 891795198181949462) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 135251071254566) (lf 1138821)) (node (lf 1351717) (lf 1008922875703066708) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 1080962878158569516) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 828747552983023628) (lf 1990891) (lf 1990891))) (node (node (lf 9740205138888510980100) (lf 3285391) (lf 8707908152260916215888) (lf 9740205138888510980100)) (node (lf 1417261) (lf 7084369458605781860368) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 9371810776238875213870) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 828752501791981604) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 1008895936929988632) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460911) (lf 6715425574329711493144) (lf 12953460911) (lf 12953460911)) (node (lf 1513254010118275088) (lf 105565330604086) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16443662549) (lf 7674674271766769500168) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615985504407) (lf 954870335466537012) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 7379481342685233922078) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 139651399532616) (lf 778333) (lf 778333)) (node (lf 3195139) (lf 108861181181966) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 135252279214136) (lf 1409359877)) (node (lf 1368103) (lf 6641512492847125954576) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 1080969475228434476) (lf 8523341879) (lf 8523341879)) (node (lf 15906709733) (lf 828747553117241358) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490069641) (lf 3441023) (lf 13490069641) (lf 13490069641)) (node (lf 130303739125925) (lf 1080973871395962896) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 7896161322331974303790) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994218402152620) (lf 882802294390292528) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 97316510998665) (lf 963857187447791646) (lf 97316510998665) (lf 97316510998665)) (node (lf 8855301943827497320592) (lf 1080963976328036376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916691) (lf 131953609769014) (lf 14295916691) (lf 14295916691)) (node (lf 13798700558169410289718) (lf 7305577262904345001996) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13745439023113) (lf 107215269232704) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 100066161770526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 131955757334604) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 91269397528596) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 13959692368) (lf 11074183301)) (node (lf 12416589991) (lf 8264852992934283558928) (lf 12416589991) (lf 12416589991)) (node (lf 70922862534705) (lf 123156845821996) (lf 70922862534705) (lf 70922862534705)) (node (lf 7449927719) (lf 891797948303196180) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743109) (lf 864770297789153296) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060967) (lf 6346391613663047041048) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047028745) (lf 864790089602433076) (lf 7047028745) (lf 7047028745)) (node (lf 9372026984762366017710) (lf 1107993270875504708) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161436819) (lf 107213927055404) (lf 14161436819) (lf 14161436819)) (node (lf 64324987412517) (lf 954846689524023320) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653364932) (lf 1144046258962284598) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577798329) (lf 134149814779916) (lf 16577798329) (lf 16577798329))) (node (node (lf 84122707067016) (lf 13423108168) (lf 84122707067016) (lf 84122707067016)) (node (lf 1515703) (lf 954849988058906654) (lf 1515703) (lf 1515703)) (node (lf 8523603999) (lf 9371909876321398472788) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 91269531746326) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 936845488106897456) (lf 10134560903)) (node (lf 828759099600830600) (lf 7084333429808762830864) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1614019) (lf 8264952088618760306734) (lf 1614019) (lf 1614019)) (node (lf 197919140266084) (lf 11812429872) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 87420906365063) (lf 774708756306296856) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781442908838841073806) (lf 94568200896536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044949476249731208) (lf 131953475551284) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8892402629997261095088) (lf 82472499068936) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 954846693886673028) (lf 11678277678) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 6936804533563976614036) (lf 1080987066072563736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 8265096213702441074752) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70927023792239) (lf 8560172032700990390284) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1288081174635470870) (lf 139646433067075) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 11585104751533025017898) (lf 9371954882630858309662) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 843877) (lf 936833943771676680) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 101166076067876) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 108863462883376) (lf 1138823)) (node (lf 10773348927599370608674) (lf 1144030864524427348) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953559213) (lf 100067101294636) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 1044920335097200652) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432583) (lf 3195253) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964965) (lf 8264961079325340647440) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736550504384708614) (lf 9371846805035894243374) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 1071946881670430756) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398541) (lf 1143997876692082712) (lf 44533509398541) (lf 44533509398541)) (node (lf 132504104607919) (lf 98966247473176) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353681) (lf 1080969475899523126) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007269) (lf 891787501600555016) (lf 2007269) (lf 2007269))) (node (node (lf 118209782161559) (lf 1144013272338382900) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 8264925058224903012382) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844770111562) (lf 8265105225299742343240) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3285391) (lf 130851414065166) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 127556503011396) (lf 2483134469)) (node (lf 12282355879) (lf 684626313297985552) (lf 12282355879) (lf 12282355879)) (node (lf 12953575607) (lf 7822320301741961707564) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 1044920335231418382) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033517067) (lf 3211649) (lf 5033517067) (lf 5033517067)) (node (lf 130304812884133) (lf 131951059632144) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047028807) (lf 8265105211006091182126) (lf 7047028807) (lf 7047028807)) (node (lf 13503584176538450182190) (lf 1071953478740197424) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 792713258540826760) (lf 1144001175226966046) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7717953587) (lf 105563317338136) (lf 7717953587) (lf 7717953587)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 6493929530858903093260) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910025) (lf 13087801408) (lf 1677910025) (lf 1677910025)) (node (lf 35737953558553) (lf 7379562407478526738462) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820749) (lf 139654083887180) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 108861583835156) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1105927) (lf 3211601) (lf 135255903092846) (lf 1105927)) (node (lf 15637880999) (lf 6641602564839673528336) (lf 15637880999) (lf 15637880999)) (node (lf 11806492703664705568816) (lf 8265096202707324796972) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040927463) (lf 10403102742) (lf 16040927463) (lf 16040927463))) (node (node (lf 94567664820362) (lf 107212048007184) (lf 94567664820362) (lf 94567664820362)) (node (lf 61026049777679) (lf 7084261376612771282968) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 8265006135112823734324) (lf 128107132035271) (lf 128107132035271)) (node (lf 1144045712696983726) (lf 1071965573368102982) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5704425491) (lf 954857684640227372) (lf 5704425491) (lf 5704425491)) (node (lf 64325524299813) (lf 1143997876692156440) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002017000365523092) (lf 1080973874617188416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16510779576) (lf 8707601870102859120652) (lf 16510779576) (lf 16510779576))) (node (node (lf 101165338624136) (lf 954873077803057219) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953526453) (lf 1144001175227039774) (lf 12953526453) (lf 12953526453)) (node (lf 17114587351) (lf 9371954913417183887446) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 108861718052886) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 882806690624864312) (lf 11208351879)) (node (lf 1044936280432230536) (lf 7822203192758487072784) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1613893) (lf 7822239238048180518958) (lf 1613893) (lf 1613893)) (node (lf 197919140249672) (lf 13154607172) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 96217938911367) (lf 878300893584719896) (lf 96217938911367) (lf 96217938911367)) (node (lf 1450033) (lf 1080958478769815576) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 123157382692916) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986913395) (lf 96766150443016) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087250813060) (lf 131953073610798) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 6641602572536254922782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167561) (lf 1080981571198697536) (lf 5839167561) (lf 5839167561)) (node (lf 115457101795695841518534718) (lf 891789700623810572) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 999886538786652302) (lf 14362001475) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548443) (lf 783720898263105580) (lf 1548443) (lf 1548443)) (node (lf 942183) (lf 1107970729612066824) (lf 942183) (lf 942183)) (node (lf 3195179) (lf 127554355527716) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3359023) (lf 101166210285606) (lf 548869)) (node (lf 319523) (lf 1966243) (lf 319523) (lf 319523)) (node (lf 1466523) (lf 1080959579623637036) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 698140415009931276) (lf 1990885) (lf 1990885))) (node (node (lf 7305658333200028598407) (lf 3228009) (lf 936856483223175236) (lf 7305658333200028598407)) (node (lf 7181017131) (lf 7084360451406527102992) (lf 7181017131) (lf 7181017131)) (node (lf 125908377215173) (lf 7379562416274619760686) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908965) (lf 15973179502) (lf 1908965) (lf 1908965))) (node (node (lf 783713206245908614) (lf 107212584878104) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1369121227842879504) (lf 783709903146827800) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 100344827939107644646129676) (lf 1080980470881746996) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577880243) (lf 127552476479496) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327059) (lf 98966985867316) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772698647) (lf 94568603549726) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510256201) (lf 13422395464) (lf 6510256201) (lf 6510256201)) (node (lf 1148553160883421374) (lf 82472901722126) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1335435) (lf 3359035) (lf 134152230699056) (lf 1335435)) (node (lf 15369347237) (lf 131956429316192) (lf 15369347237) (lf 15369347237)) (node (lf 1564735) (lf 9371765739143089799212) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 85221547442188) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731907717) (lf 3449251) (lf 9731907717) (lf 9731907717)) (node (lf 59926403915789) (lf 7822284257551779889168) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 131953072898094) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177963) (lf 882796796832153638) (lf 16175177963) (lf 16175177963))) (node (node (lf 10035389090457605734408) (lf 819741998096760862) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751766673) (lf 7084369463003828371480) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898621072) (lf 8265042165009354391606) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16443416757) (lf 7305550241306580729868) (lf 16443416757) (lf 16443416757))) (node (node (lf 6715326495144419672198) (lf 12215148598) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 810734799445983262) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827027) (lf 15033172044) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 6494001589552452780046) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 127556637229126) (lf 9463472261)) (node (lf 100617059360903) (lf 6346391609265000529936) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292319) (lf 954857684640301100) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 10403086356) (lf 1892455) (lf 1892455))) (node (node (lf 3020038157) (lf 774708755769425936) (lf 3020038157) (lf 3020038157)) (node (lf 8707709976289488486540) (lf 16107307024) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120437257) (lf 1144046258425413678) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090799) (lf 936849887965347896) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 936845489248239752) (lf 864785697394393132) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388627) (lf 9371810764144247308312) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1080980471015964726) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 101164465455116) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410057) (lf 131954281570368) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719541) (lf 1080969474288910366) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810645) (lf 123159664394326) (lf 1810645) (lf 1810645)) (node (lf 3277079) (lf 9933160468) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543626759) (lf 3277145) (lf 891802894763343908) (lf 1543626759)) (node (lf 12416491657) (lf 94567664025616) (lf 12416491657) (lf 12416491657)) (node (lf 106115624304816) (lf 9371909854331165917228) (lf 106115624304816) (lf 106115624304816)) (node (lf 16040911047) (lf 882790749182656534) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603766799) (lf 954842291477438480) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122137102) (lf 1080950782188306456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595131529) (lf 8265042163909842763828) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507191877809) (lf 1099005862830047336) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5704687637) (lf 810743601377476654) (lf 5704687637) (lf 5704687637)) (node (lf 93091568025196665124454420) (lf 139648178307096) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7986667543) (lf 1144019866924712000) (lf 7986667543) (lf 7986667543)) (node (lf 1007731) (lf 6789194529629104635916) (lf 1007731) (lf 1007731))) (node (node (lf 156136825323532) (lf 622659) (lf 156136825323532) (lf 156136825323532)) (node (lf 1581241) (lf 139648580960286) (lf 1581241) (lf 1581241)) (node (lf 12987084341976450695248) (lf 698139315229851656) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178789) (lf 792716006379618326) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548883) (lf 3211569) (lf 127554489745446) (lf 548883)) (node (lf 1368227) (lf 17046683715) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 98967589650476) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 747682759690207244) (lf 1990887) (lf 1990887))) (node (node (lf 40133852274697) (lf 3162479) (lf 936857582734803014) (lf 40133852274697)) (node (lf 15772000427) (lf 8264952072126085890064) (lf 15772000427) (lf 15772000427)) (node (lf 1026930679425286276) (lf 7896071250339426730030) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908937) (lf 1048699) (lf 1908937) (lf 1908937))) (node (node (lf 26939175854093) (lf 954852741401444376) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751783085) (lf 8264925054926368129048) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388905489) (lf 1080987067951611956) (lf 44535388905489) (lf 44535388905489)) (node (lf 64329148440629) (lf 738665114269679624) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 100615582834835) (lf 954862082686615587) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633258007) (lf 1080958479172468766) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549285556453179416) (lf 117661166649416) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 211114890362944) (lf 91268994875406) (lf 211114890362944) (lf 211114890362944)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 108863999754296) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 5829855753602429288464) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523358271) (lf 7822284272944942678060) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 738675560569667598) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490004101) (lf 3359103) (lf 13490004101) (lf 13490004101)) (node (lf 90673421238059478307651596) (lf 900799095412162576) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453701) (lf 123156980039726) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057823917) (lf 1071947981182058534) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97316511015049) (lf 10603749406) (lf 97316511015049) (lf 97316511015049)) (node (lf 16174817457) (lf 7822239225953552613400) (lf 16174817457) (lf 16174817457)) (node (lf 7718215763) (lf 954863182198439990) (lf 7718215763) (lf 7718215763)) (node (lf 2023543) (lf 6493920523659648335884) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 1144014371850010678) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 1080962877219045406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728667) (lf 1008922871206674508) (lf 1728667) (lf 1728667)) (node (lf 3260681) (lf 82473304375316) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 127557308317776) (lf 10000375941)) (node (lf 12416508069) (lf 711647911062257680) (lf 12416508069) (lf 12416508069)) (node (lf 17114325151) (lf 1144008871808434220) (lf 17114325151) (lf 17114325151)) (node (lf 7047274535) (lf 792718756500865044) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167751181) (lf 810727102260609040) (lf 5167751181) (lf 5167751181)) (node (lf 26941189349415) (lf 9371900831738748370960) (lf 26941189349415) (lf 26941189349415)) (node (lf 7047094345) (lf 8264961099116549947444) (lf 7047094345) (lf 7047094345)) (node (lf 140203773485231) (lf 1044942876092203076) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 900814488306475052) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 1080973871932833816) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 9371909859828724056118) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372058511608756486326) (lf 127552744914956) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101715094462601) (lf 109956263641123) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 7896107270340352737310) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338079) (lf 139653010145376) (lf 6510338079) (lf 6510338079)) (node (lf 3375389) (lf 8560172037099036901396) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764917767) (lf 3539291) (lf 882802292578353200) (lf 4764917767)) (node (lf 15637881009) (lf 9371720687753653223440) (lf 15637881009) (lf 15637881009)) (node (lf 581699) (lf 98967723868206) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1098963531296833558) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448974183116652550) (lf 1144003925214478352) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 6715389545532692463640) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 954862082686812212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789224625) (lf 78074452492296) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117108257235077) (lf 900827139535339566) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996881045) (lf 9371900836136794882072) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951430) (lf 16107700288) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16376365244) (lf 8707655913298387664908) (lf 16376365244) (lf 16376365244))) (node (node (lf 1302559) (lf 16107462732) (lf 1302559) (lf 1302559)) (node (lf 499755) (lf 1080981568916996126) (lf 499755) (lf 499755)) (node (lf 123709958095056) (lf 828747552714588168) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309861) (lf 936831194455736342) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 11141120038) (lf 1204357)) (node (lf 29140078338053) (lf 131955623100451) (lf 29140078338053) (lf 29140078338053)) (node (lf 499765) (lf 9371756731943835041836) (lf 499765) (lf 499765)) (node (lf 1925315) (lf 882790748511567884) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143286557491204) (lf 3342703) (lf 1098992666878574672) (lf 9740205143286557491204)) (node (lf 26941055131685) (lf 819734302119346192) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027736550504451858498) (lf 900815588086579246) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906726091) (lf 882795697320525860) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398543) (lf 131951596429336) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879702673) (lf 7084360455804573614104) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353737) (lf 7822284278442500816950) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662517) (lf 8560117987306438590472) (lf 16443662517) (lf 16443662517))) (node (node (lf 118208171548823) (lf 963869282075697204) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 95668115193886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 7896161336625625464904) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 114358739402766) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 12349079608) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 6715299469142098378768) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4228243487) (lf 9371810775139363586092) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 882790748645785614) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490135177) (lf 3506559) (lf 13490135177) (lf 13490135177)) (node (lf 97318390243469) (lf 9664299024) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416071) (lf 8265096203806836424750) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 891809493645049904) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 1008895937332641822) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 9371765728147973521432) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 1144014369366573110) (lf 16309215443) (lf 16309215443)) (node (lf 17114783987) (lf 8559955859918876213260) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759301653) (lf 12885426211) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 7822239229252087496734) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 1144031961552699468) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 96766955749396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 135255500439656) (lf 13221666949)) (node (lf 11879637129) (lf 1080950781651435536) (lf 11879637129) (lf 11879637129)) (node (lf 11806208975238779568176) (lf 16107536428) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798663) (lf 936833944576983060) (lf 7986798663) (lf 7986798663))) (node (node (lf 774698310208405636) (lf 878307490117713936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026184060943) (lf 6420178589958019465240) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614661) (lf 105565196386356) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080995317913796782) (lf 107762542444612) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 963853888912982040) (lf 33538930286629) (lf 33538930286629)) (node (lf 990909030104334484) (lf 109964048269376) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443580601) (lf 135249326424076) (lf 16443580601) (lf 16443580601))) (node (node (lf 101165338640532) (lf 13422362691) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639129) (lf 963857187447865374) (lf 12416639129) (lf 12416639129)) (node (lf 15101321431) (lf 9371954912317672259668) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 96767089967126) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 7305793459875714990136) (lf 11208302727)) (node (lf 1044936280432230564) (lf 7379481334988652527632) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630403) (lf 7084369475098456277038) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760200) (lf 11812167728) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96216999387271) (lf 783715955561054232) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715651726) (lf 7822194189957278826520) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128656485138570) (lf 1144013269854945332) (lf 128656485138570) (lf 128656485138570)) (node (lf 1085498367919390896) (lf 7674521149379438624776) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 954862087250813074) (lf 13087653934) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002857885867424759972) (lf 9371954879332323426328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553853078) (lf 1080980471687053376) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 115457138711704186634747998) (lf 8707745985290935238668) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1288081174635470862) (lf 14227767363) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1564861) (lf 1144046257351671838) (lf 1564861) (lf 1564861)) (node (lf 876645) (lf 1044920334828765192) (lf 876645) (lf 876645)) (node (lf 3227943) (lf 107763145932836) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 114361021104176) (lf 1204359)) (node (lf 10773348923200854310916) (lf 1144030862041055299) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581245) (lf 7822239236948668891180) (lf 1581245) (lf 1581245)) (node (lf 8929278100447367282850) (lf 1044912087619141644) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731907719) (lf 3277173) (lf 9731907719) (lf 9731907719)) (node (lf 26941055082509) (lf 1080963975791165456) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023060679) (lf 11677564974) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071986469458493610) (lf 1098968479434702884) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 44533509398537) (lf 1144021517937393688) (lf 44533509398537) (lf 44533509398537)) (node (lf 132503030849681) (lf 7896017195049270280216) (lf 132503030849681) (lf 132503030849681)) (node (lf 131956429430984) (lf 9371810780636921724982) (lf 131956429430984) (lf 131956429430984)) (node (lf 2007253) (lf 936823497874341896) (lf 2007253) (lf 2007253))) (node (node (lf 100615985488019) (lf 1144013269854871604) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 1080959578684112926) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 9371909869724328706120) (lf 1827037) (lf 1827037)) (node (lf 3293443) (lf 135249460641806) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 134153572876356) (lf 4630618117)) (node (lf 11745419399) (lf 83572547584016) (lf 11745419399) (lf 11745419399)) (node (lf 12953575599) (lf 7896107278036934131756) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 1071941932995690510) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3244417) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 1143993478645645328) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899528713) (lf 1080981569990737966) (lf 4899528713) (lf 4899528713)) (node (lf 1648378493627318318) (lf 1098975076504469552) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 936828446616682632) (lf 783720904101576748) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7717969971) (lf 7822284261949826400280) (lf 7717969971) (lf 7717969971)) (node (lf 5704933445) (lf 16107618358) (lf 5704933445) (lf 5704933445)) (node (lf 17114783959) (lf 675616918509633548) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410071) (lf 954868679756505152) (lf 3825410071) (lf 3825410071)) (node (lf 35737953542169) (lf 864777994974527518) (lf 35737953542169) (lf 35737953542169)) (node (lf 761941) (lf 117661971955796) (lf 761941) (lf 761941)) (node (lf 3408145) (lf 114359142055956) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 135256305746036) (lf 1006706695)) (node (lf 15637733513) (lf 6715389541134645952528) (lf 15637733513) (lf 15637733513)) (node (lf 11806492703664571351088) (lf 1080980470344876076) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16577798375) (lf 10067337238) (lf 16577798375) (lf 16577798375))) (node (node (lf 94567463469188) (lf 10939924496) (lf 94567463469188) (lf 94567463469188)) (node (lf 91276186993368266130636814) (lf 711652309108768792) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455614601) (lf 900818886621462580) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192107241) (lf 1107994370387132486) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3556974613) (lf 1008900885470511148) (lf 3556974613) (lf 3556974613)) (node (lf 64324987297813) (lf 116558433779736) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 12885524544) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135256306679992) (lf 6494001588452941152268) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1302683) (lf 963880277192015939) (lf 1302683) (lf 1302683)) (node (lf 12416622745) (lf 116558836432926) (lf 12416622745) (lf 12416622745)) (node (lf 14967038111) (lf 1144046261109768278) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 114359276273686) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 7674737348549831868472) (lf 13355835527)) (node (lf 1044936280432214152) (lf 7895990169053459496976) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 46734412161093) (lf 7896026214343152943150) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175145191) (lf 13288824902) (lf 16175145191) (lf 16175145191))) (node (node (lf 6420178585566483398790) (lf 864774695835664408) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622125) (lf 9371720692151699734552) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 16107601972) (lf 59928551661581) (lf 59928551661581)) (node (lf 111830139851395719213236274) (lf 101164197019656) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1237015) (lf 1144009973803499566) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 6715389548831227346974) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167513) (lf 9371909865326282195008) (lf 5839167513) (lf 5839167513)) (node (lf 140204243271902) (lf 8707800028486463782924) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 999903581552459926) (lf 14362894422) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564851) (lf 95669054717996) (lf 1564851) (lf 1564851)) (node (lf 843843) (lf 85221279006728) (lf 843843) (lf 843843)) (node (lf 3375405) (lf 129753378816036) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p33742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x171c38f877288d7110c3c2417d8ede1dc4380863b0c3d05de0bb801702f911a623583f708d11e4e02b848c8f0f00443cb87948e631a6c27b41078106041a35ec7370f06169c38546918bce1dec255c8af10e5129645387cc820f11dc2b6866b0955023622687868117192433d400980c2018c032805f02160234045811b02321cc408390451f2a3f7480e900b05d212943238008878718a410f400984b2411c0048001049a09547fc902f0c520f0a252c05d04b2411c107800900020954125902f049a0eac7fc904b0c52192c1e1c679110a22243cb879d0fd2209410f83c3052a0a9c22990490dda0cd2083c11902160184031805f00ba11dc2528e5d1f0e3f547eb82e90cde041c25590f90bbe111c0ff44a588ee046408d810b00c6017c02e84a50d22407c7cb900d0fe219bc35e90f88d23129408c808b011a042c031805f00ba1a443f887932026199c888911d09ae40223c9c05d0cde096487c879307563e647ce8f9f0dce192c88e86d709ae1a547c990e51f351fc63f88f8f05da404a3f8c2eb05d23e72348cf91200a40941778792894b046408d806300be0174252901f1f2e4034174825921f20e741d58760894b042c031805f00ba219425287f10d2209643c98f988fe3449c807469185d209647cc44a590ca11dc398808b011a042c031805f00ba1a443f88f8f2222041c80484d7094a06940cb8b288fe3042c02e866f0fe21e4e87c866f08ee1af608381a509551a4632488650232022c046810b00c6017c02e82cd2042444488784d7223a44dc3359011202a1a44311867d11061e4c44786bd0eea405a810c2e90cde01743f8d11d09ae3e4c3f8824d1f19219623b811901160234031806500ba4014337912709564474810856109ae192480d87f1224621947f9853d0a823edc813814b00aa0dcc0bc9145033a43fa8a6c3d70ec1153e22487808a97152c2a785b2a247002c0009122a29711dc26e8661095145268958822a28f22a444148678f3a219c2c7513f829606b2894c89510491cc608c806100c6017c02e838122521cc47c38fd51fae0ba487c51298702046408d808d00c6019402f805d001200048228f95203a402c174820f0496180c30686470cc609348238ff90c5219e444287970fd2087c14a82a7227e4122398c1190236022c046810b00c6017c02e8477228e40347c790050e62040c00a91112012135c88e8603091d444602e9127201e11dc08591112026199c255856d2252192c80a4731a28e018c02e811b201a017c7c79127201e0464802808b011a042c16682ed2026444488784d7223a44dc33590110e624052888c05d224e403c3248477021644a425586030c1a19ac80a911109fe1fc48088ff10dda0ae435a512980ba449c80786270ac215b480a911109fe19e48949010a28f0e0408c811b00be017487c9147203e0ba47cb514780ba0e0487c866f0232018c02f9147221e135c88e51478702017487c808d00be451417582e904b209347ce8f990fe23e328a2c66f08ee0464046805f00ba3e44177912709564094810856d0fe23fcc1278760a28711d41068059005d450629885b2a27f1bb435a513d8a7a163a89dc63d091544e626c9124a26f1bb42915135a25a19e2899c28b058144c6454888ea25f38fc2d9512da256221243ec64500b2123a398c6510016002431186910cf2220c3c9887d111e180439886bc908b21c442248658a862192895c8ab0fd144a644486ed0f3a149443385e30b21449e26e91258cc24472879c05506e605e23f8c6490c4e002400090f30cf2032c446821f0f431e843f851238c4e19e4871848490cb032443250e589fe4392890c89510cd447e23b84a4a23b11dc253511b8cde0bca885c477221544668708e328f4f1f942f387a710f544162e78c548fb744143ed51178d6e0bda88ac63f0d69444e34a86d2a223192c872510f9f26406c1749008a21b092c334866d0f0d442e33784a6a213083c12551078296069a882c8b110e5440e0b5816f005d440614582f6a1ff407487c9004a1fb11dc25550fb88ee19bc25550f9841e19bc12550f785161ac416347b791421eda87ac41f08cd43ce32490e4917f228445f50f191562102877c7d110e920064568800a1db211443887eea1d71a3c27a486580160004240858f108222ac43250e9902e229c3e950e787ce1a3c3b050e58016000431384830cf2438e42088ab110943860ef81e30201437e14582f2a1bb183c30a86d2a1b7180c30286d2a1b30f9423050ab87b642aa86bc2110426102a86ac28b058d431e21490c68f471e8c3e08122a1a720dc3e8c8ad0fa1434611184210581433e41b8815915a2052866c47908f616ca865c34121930a2c210840aa18f0ce41cb50c587a6076a861c17103b943060ef819503fd42fe3208490a17b1f9c36dc8a90fe51b6636c860d0db50416082801d020d20f63d3883ca1771e4c43e86009017226440548079162201a85cc14b005d42de0ef8200a16b14c42ac50b383ee42c641a90af91621f6a856c8b70fc721e43f148af916222ba1ecc3d92157106c23050a988420b0a853c601110622a443e50a5915e22c441a50a38856104c17f845b018e20ec0f587a58f4a1f5a850c0c703d6117e09187d1115a1efa22ec45f07da117284fc5bb082607a284ec5cf085a07d284dc0b703b942661de842908b9) (ReplayFast.packedGroup 6 0x1ff414440118f3600423ccc79900211e463c880108f3f1e7c00851e78cce128a8e9c06b23cd465603891d286ff11dc1bf424b841e092a8c8c20d2321087e316821ea2c701c48b147318bb2465223cc4790e611e4e23a8792a27711d489d415783c2055a27bc47909ed08ce1068232891b11d4246449388ea124a254c47709510d2e109834a83fb077c0fe420383be080a0fdc1df03f5123e23a848e891711d424552098cd648223a6c4490e9943e604290f890fb11d443e4fa380d601c47d15243880a10041d752418a6215ba91fc18d005d472633691c8a47b132445245f78bee1afa8e4c7010e9d08ee3278207245608ea165c14b23910b1616283fb059548ee26d911ca47301e487e51b1899246c291bc0bb01dd48d602191b0a46705cc01280d6a28f01e4891c66722391fce32687f3228e464a865c63d23e1212622290ca8faf1f5c1fa8879105d05e61a681788ff720cc3fd47f3840e11bc3f988490476126c1c085610359022e103808b05aa448a8a2c20705aa4512918c1ad004a040a046c5dd011948be22983c4914b010c72e90e323611a462e686908f931cd445287c8a45b0e24915d1110cf148a600a8102a44f189c3269184a36311b431391b0a44b083c13d521980c619e4907921a8e07434c22b453b88de48620a9c7030b66054c29d50fb810a43ea8c7c14f0b6515462a8918e890b11b42425223840e08ea8f9c2070c9e47ca910c64d0931473e10391e705ba473a90fc64d238148760868094a2f3020410783ab22f1486e01a81c3012d48662b2849aa373081c8dc52178c9e474290ac6270c9219da909c119012948463129192a30f1ecc8c38676a41f461c3d94149829206e40c5520da2ae0242905c661095a4472904c477010615b4254400d801a03ba903c661094f11dc03c84a68f7322a43dc5205a21e0c1a901c5d90bdd209e458882707e91f1e3e388950f5d48062218466a3a3081c8e851f78aca47da8ffc6350d2a1b7c35a51f788de196c8fb838723a547f602480b8a3f711dc33084e1094d157e3a383b28ab7156c2d0855ea3f31d1c2ba449188ea12428fbd1c7093547d624c884d81de1eec426510fa21e1fca3e2c8a90f8917e62fc85f523e70e1c11d51f188ea014c24751df80ca477c04b4389840e0e228f7c36d02ed47b63088613005d47ae1668102872311bc1c8856923a6471e8e38850a3d311dc31a805309b2123a8f3c65309310e9e39b861e87470e8c1d3840aa3cb1b7c8ee48a59066229243fc8ab10fe18028f1c0bf0256040a002c00503150e2632c838881371a5435a40998132000404d51e188da00e424251df8f6620cc4299162a3bb1a5436b513f839a44fa8edc6df0cba1b5a8ecc6df0dad475e3e887dca2a30a4c2054841a2a221028eac0390aed474e103865b0475456610381bb070e456404c51d185a608e28e7c851238e08e28e6c04f1049472e22785e103fd223644687faa347193c1c391a32222470a8e4c36d02f1471e43887f8a38b0aec06d51c38c4619e28e0c7b31066214c24c51bf8cca1d3c8dec6150db946ee8108882a3730b5411c457788da18bc2a084848aeb15d42d38576a36f021488551b58a6215ca8d9c7010c82187a8d8c543090942fe23a90bea35f0e448d1488d9066223433a45698cae15a424d51ada326019444587b1812e0ed643887b087670ecc1ff83b4a357011c094917c9f2708147c951a3840e468a3ddc8a10f7546a600b8013034d469e00981a8a34b081c11c9157012d468e327806d0475128e23b84a2a34322543e3437f80fe129a1bdc37f07f20dea8cfc1970bbe15ca8cec59f1e1311243c141af838e070c7dc41ab835e007c0d5454f8e82153a77dcef11e120d7c77d519ba3363ee40df8faea33707140dc8fd8a333052c0b951978a2e17c28cac3f70f09200e44c8802900b20fc40251938c9a19e28c8c6450465463e2a685b284030ff41fb85db04013dfe0658f7e8497111c225824aa31b2b7456c83b915b5462e22283aca313052c0d45187906622328c2c6792307220c45488490931087e102803d054e087a8c0c0bf020545fe05f80fea2fb02fc06d517b841e45e6336824aa2ef0c842f9c3e708d117c62f9859f0be120c61fa883f106145d645a881f914e207a8b9c2c305960a3406c517187ce11828b7c0bf01b145b60f180d8a2d714cc385489d915622728b4c0bf0201459e108828d005d43fe03290fe87130e2411d5165887e11828b1c65b093311bc24c516188de01c424d489f912a227a8afc341081545761fe84090581456e10786690c3d456611d91578db61ea28aac2670581454e04a87e98fd2454645587aaa29f221c408c8a11021451633b91238472444636d8882a21f22a440650ff88de126404a90e5909222a43d450c1803e00940804863914e218a824c41308b1120e2368482892f11bc24b50278fce40864548848a023081410f500d80ea02e27cdc46d0c4e131424147b78f6e1faa381c7030b653e4e1ac86290082088272ec627099219e2594c3c10fe622a4410488f911e04740878f96911f3c9408b8f4c90cb1cb43b74825829605d2070c5e1089e1e1206ec0dd002a03823f8c51102451f3622390c08e9b17743a687828f3b10cc0c081f48f2f1cdc3c145978e521c6430f45098bce116c43b8879107507fe0ef81fe8a0b14142cb85088f2b)) (q (ReplayFast.packedGroup 6 0x4d6620f9358a68f112c9a3536988761de485681f6a6cf19ac251536582be07a29b1c5d926894d861ee8468a6bf1c843b7535d8a3217149ae934d1b92364c2be8dc2a67b033c99e535d883e17149adc71f0edd4d6618d9357887e119a9aac7330ef14d4e0c28396a6a30d54413534f8672209a9a6c5d70bd94cf623f85bd267a14129a5c82f0a014d2699e85028b7b10542de80cf02ce07b29a3c0f911594d162e185eca6870f941968468a6830cb42f9533f81f20bda99ec8570fa94cee2ac93398aaa4cde02b90a0829f01540a7533587a211a2999c17f26631cbc1d8532f847a0bc2996cc57019e36a2995c083223d0f3e21e83cf08c91fc606580e7060207dc3f887c10fc1439603184bf0cb6025c872849aa65318cc95748438a86164c890804310864a528c4c1cb231148d62709234a64f1b041ad9148a64b017c0898090a647070495687e9013142e603d90b8a643196c11c531fa55e04648a9531d876a02620a6c14d06954c6e03e927a829f053c0b953198c5200dc3d587a922561b6c102822123661054141880aa62f00dc08c915325e5002604b80090131202e32780632366202c911531590120b92405c33908621ff6172880b0ff94c4e3148676a623042c87f530f8bb21e0a986c07f224546c601a921b108246c25e7c547179d4c2e1da888b2613193c33c4e5d8c9e39723ffc1870f0d0b6631480370c9e017c3d587a922561b6c102822110de46cc9118339082a0b6416d88270ffe0aba983c03509964a52982c35904354b7e32292dea60718c41af809126031fa411041798c6605e2382c70506954bfe027926aa5fb11541e252fb809e05ea97cc05309194bde08990fea5eb15ac87e52f38c524aba978c64500b2124a977d2eb01314bb604a92eb876a4a6a974c64d098200dc973c62925b54b9601990fea5c700e404b52e18c52192489a92aea43b00cc02f921ca5bf016424852dd8066192408d92dba30e0252174c2e923c54b660e38098a5af135c8f852d58c924612969c63325294b463199011052a45f2967c63909c647c285fc057217d20be42b882ea59b18e495b51b98caa46e2963c08522711b0e32a886c8d830d6c96345fb8d8217ec36152cb81064492964c63309054ae633092b8a57b1954019810d25794b1e3188220a42318cc90852c58ca600cc08d90fea5870d041d85149a2920f02949c54325254b0632a8238a57f19540318115257b0b7495dc09522ae08e295cc4dd06fd4ade26c848ea56b017c8e990e5012548a691480b8a56712e433b52b180e604a405f927ca55f00f414f9010a55b010c955c35904414aa6036838724454a9e9438884a54b0d0422283b0a29f0c1c8a7867aa547167c2b952a182e242d20c8c19102ad4a7e8e891111cb94a76337923aa537222c33d52998b4e17aa94bc0450c664a541ac88470f42088294ac54309094a4e319901121da1212948cab31476060c526528f85fe28c2433c53b0aca219c427528d8c9e4a2e7c992898c5244d2943d12b04414a1602286290cee2214895901125070a548d54179808a1214110853d02f147de32791f6a5031e6c40e8396a4ff018c90d524f8db649f48ca8025249d1fee32d807105aa1fea93ec65b00e21b6c8f58238a4f70bbc93cc669221149de8718d24a4eb19348c1453b80de14ea939c8030ff9213603591d305ae2132938c34106e949be1a4916aa4db0a4c30f526b8aa6124a934c2d714f5499e92e91aca4cb169c2ab4f9b89f63e6a931d0dd0e9d49862e2876aa3e701b48f9525f8cce43f28fbd1f7238d19f633e91c6a4bb220c92dd02122c519f636d867ca4b3113c92bc5e1216d49564419192a4a71a542b45251a1e2221472e524f870206b2886c6250cf1349601f910c979f18bc2424bb397662f3c0c08d24976706140c18bb2a49b061424d524b8c4e226a3ccc79901dd492602687bb8c72123a3ccc7bb0f3119f6441867b8cfa17d433d52478bb607f285fc553217d491603c911ea46b01e4454522d8bc2080a90bce990b65484627e8482a1c7438c8d651f7a22246b28e7d1ad0c4e010c44290f10909471e0349216a367193c11c51ad8c4e19da8d2d163238e46528a2c29906a21e6a886c4fd1f35431e3b187010ec122ae03588aa8ff71fec8b150a18c7a123a458c447115b176c85b48aba2c6196c16987fb90a61fec11c48a98cc212a20a9d0cd02a5229e03191a4914713048d648a18832428244dc64f22892266327867a912b193c91648818ca6473a43cc07123ed21de107910c90e312f4908486f80be485a436c06323a117e603685f88ad311d48d9439180e20e421e1c46f0ad1081610283c2843b081410e421b840a086a110c20504411206236848090d70ee48634237840e08da24dc46f093508e610382388efb1d943be47798eca1de23bbc7650eed1276237849c8ef71d943bd483f899248d23f2c83f0fc91f6641f87d88f8720fc3e1483390f221da3dec8330f791ece41987b28f3f21c43cf485190e2214242bc89910ad1f0644c87c0902f229c40b482b915a20aa3cdc8ad0f3520b6458882c903722c440d4869912a228a42fc8a110bd0a2645582888f6b22ac3da479191521e4237fc89b0dfd180644086008b3b21bc2ce482f90da1672416c8690b3920ae435859c87eb20bc1fa482990560fd23fec82d07e91e6e41483f48513) (ReplayFast.packedGroup 6 0x1ba41298ded28e70b546f783fd080637fc2318455192550ae37494730dd237ac14f825d1bde0ff42018dff08c650aaa39cdeb053e37e420484031bda0bcc16a8c06a8e31d5c3b7546f897e132c765546d806e00cc70653eb80aa4faa6fdc05b1bf63a0aa33c561073d37ee32e94110d2a1b842d584031bf60ff42d287510edd016ea08840903c20ff40f1805b28ce51b4a37914305825182a37c4ad224613546f984b31be151b602d946d099e37d2a36c4d500b551aea3584cd09a63b32a35cdf5098a37c2a33c05b09aa519aa34c5b10b5616942d7921728d23b72a33d4671cea378c6fc8deb28d31924314940325e5519e02d81e103c6450c26a84c91be151960678a5aa237102420181e303be042488d837ea8c70ed444591aca8c318f49eb510ba21609e2a2fc03328ad51761ce827ea8b33b2c9748e96a8af193487f5455823e046470d542182323822974c06525d1500604a80651cfd48f608981191c0147be038889a9bfb02ec087884c9bf71e0c369405b9cea07840f1805b1bfa378c6f891431bf637aa6fece7d1cea07840f191431bfa383431480370cf62214445912b076a0884a00834d036606f40e18e071c0639be02b91989bfb37ec08c81e303c2450c975803303c2077c00480950366071c0de80631d2a3984a108e909bf74bcc895945a80b7016c73a439f80ca126a02dd2eb073e515402d90f128b5016e01c862708fa20fc24285770a7a39e46fe8119001202540d9805b00c63ac48f78e4c80b737f408c809500ca00240de81b303c2078c107824f1bf6395402d94569bf7077c6fd4dfd9c06388c1b681770366073404b80611c0d37ee883817706da39ba1cfd4551bc637bc6fd86470c92192c3278df91bfa37b41cf91092636093c1668de51bd6043c14f914e9bf700fc31381e10cf248f44428de721e244ac2428577265214f46fd8deb06da01540bd54558c4e0784a2c8679247a221444590f122560ed4a2a8de31bce00fc99484850aee37ac29e8dfb00aa0dcc0bd5459a8b2516e442867aa8b3193c32681e103c643c4895883f0cf6222c1da94551bc637cc6f68de72652083c6f5805528af11dc01754558072071c0049400a8a71a548ad5451841a083c13b544f88ea11dc278544d8c4e18a475a80591d25512e0329449838e025a8f6c1e103c647b2a23c2f302111f1e3e3818aa88b1c7c2ac54438fd20242a17d42f043d510608e84fd14c950fe53180c91871506603081b5012130361fe8407188e059ca0c8c0d07be0dd2a1ec0bb021e0342a1dce7f09663a0aa1cc0a714ca04747405437895a19eaa1ac06503c6077c08482ef1c1e50ce32d940ea863019431184c10c9a4b6aa17c7ef076a0022a16c4bf09a23b62a15c455186950a624188410129509e0f181df05de0422407d12b101d50961ce91a8a84707840ef81b3038206d474a8e6128430e740d3541f80c646e2a03c1e303be501aa0ec2d7021e0c1aa0dc109225d50660b08af2a82f505c16b82d31d5d505e2d885ab0b4a16bc71882d5225d50560f181df0211504e75382d31c6d50461fe85a50ee1503e0f181df02124384166810b257550368ab8094a81710b422c495583c2078c4a98955005d25660f081e312ae2564017540982624382a03c13101fd501631392daa26b44d41025403a256221433a494183c2078c4a0893f005d50060f181df01324c9408581011c0121962e3842310c94ffe06781eaa7fb08f41e9827ca7f71b2c88e53f987d61a2c0ec805504fd4fde31e863b0aa94fd62ef8747034a15ca9f9c6890e86127c36582410ce120e640f88388d371a6c2d953f18422083c17853ef8b764d929f6c5cd0eca16ec41553eb86e64f42853c29105ed1cae35686a70c3d1c6e38d872b0c3d1a9635286a3214d4fa622385df034a07fa9f3c5cb0b9a35fa9f2c5bb27b54f8e223819503f54f862ef819703f94f7e2ef819703fd4f7622381a303f50fbe2dd93db056743bc2f342ad85660fbc15653db8832031c0f553d98b9a173c5e453d78dc2026a0a1c0c301c6050a853d0a70ced4f5618b81448bd7175c2f5539f81620cc49cf53cb88220bfc9e553d381620cc40a353d18c8608ca9e7c68b0ec14f3622682f98e7e17743c142f585f2100417a53cb85060aba9e4c23d07654f1e36693c2a78b08f492182f2a78711343c253c18b8a480a9dfc317025a0bda9dec5c50ee14eee1f293a682af14e40ab5381883e17149c0876e879f107c1e753b987d211929dbc41f0ee14e9621f93a4a76b106c1ed8464a76710ec2ea877aa763110c23250ab887e42aa9d7c29706c1441e1ce8081220d0536383814ca22f038c88b53ad87ba11929d5c7410f054ea62e1934ca74f0cbc23453a5862a119a9d1c43f063a119a855c31b21554e86366854ea73f0fac345827ea73b091c8c5539b8d5e1aa430f5399885e1de29c4c42527114e5606a9394a72f088c1ba539581a600ba9c9c425272317143b75175a2ea1de29c7c1710ab14e362ec85eca717207c3ef53898b8a4dc29c3c6cd089a0bcc03e82f6a70b14d40ab53838a3a17c29c0c4430bb211943a98782a6ff088c1bb5357883a0c3c9ab537d8a6215c29bdc32926e94d7628e935ca6f317149a6537782e20de29bac3e908d14dce29185f0a6e31ac43b852638cca498a9b7c43d07a211829b6c5db0f994dae21e83d108c9))) (q (q (ReplayFast.packedGroup 6 0x195c1608e8100b639d470487b510be253447184b9095e3b3a471c11d11c602bc0538955955e033c53148e383c2078c471802e929b07840f1804d005e12dc471c8e3016a4382471c94d119b0a7c738485fa8220ff42048657058247fa3dac409080650aa2fbc3fd0812195c1608e811cea504423a85f71c2e383c257865b0ff638848ff92671c3917de3da83fd0812195c160847500363a0402d8e7503c6077c08089590bee1ede14f8e968bef13f425785f68f6b0ff420486570582504423a8e811cea100c17887b512ee505c8ff87b71d5a3a9c32684b924ed1ede32d82d31c6e12bc93b8e3c8f6b383c70082d312ed195e74081e303c2083402d804b005e13bc73a8e0903c60784106804b005e450c73e811d09fa12bc46e85f7816a274a277c4771cfd0c2e16086b480b739d4204840303c6077c3db830b1bea51542fb8ee300b60bcc755810905aa12060a08a7a80b71edc1858df51bfe3b6403284ef1cea515470d805b090207840f1820f0cae3fec14f825d1d8e217c3da802f08ea3b3425a94448f6b01943da8057096a3b3242fcec71cae483442ed44326091ed614f8095263e1eac319912b1d9a4c1491e46579cea1edc02d8dff04a612022fbc5f728221a5473a805b0f6e37fc24086df0cba1b5c1858df51db2019427784090806195c17894331d55195ea088e7500b61edc6ff848108120ff48ff8253058117de3db8dff061650b46fa44898cb643fa185c30b091213be0f081e328da450ca104489861637fc2448e19097639d43db945528220ff42d290ff0c8e194c32d86571c42383c7128695286a083c0a088e302f9122673a805b0f6e37fc240848909fa17dc1858ecb097650443da86df09dd1ed63db8dff09da364a2fbc30b1cea1edc02d8dff0902504420481e107fa078c8a182c1265a078c0f091430b6216ac2d285af0f6a485c14f942d0bed1ed60f181e1228612ec2fb829f0f6917de3448c3a8617122473a840903c20ff40f18de309fa37c423a9143058237ac14f8957005e015c1858de68913504473a805b0f6e37fc24081e103c612246f1885f1bd6450c6f885f70dbe36a22fbcdf3095e00fc08e81e303be37e43298dfd0a2a379442e885b021243c489882cd0bee120a42fc3fd0812085416084891bc639d414f8c4486170ff420482150582378c73a829f007a04746ff805b0f6e120420181e303be056442f8a670616511c0a0485f87fa102410a82c11cea504402d87b71bfe47fc240478787fa1694a38827489131edc6ff942d1cea1edca2a8dff0912386403281e103c61e1c70691432842385c04a87ab21e237da3c3c065006e02543d6885f0a29122673a805b0f6e37fc240941108120ff40198787042a233416084891d9647fc277d2c51da112263db84ef1cea1e1c1fe8409042a0b04a2a8dff14ca255461c814100ae12246238c0d1caa00cc0f181df00ca4b1498f80950bea1eac895821b0212503c0b38e4d1cb608f493d47879cea1edc02d8dff090250442d8840907fa16ac2d285af0f0e0b0490b87b5a58a51f23c3c4ef006639d43db94552822016c6ff8481139e094c7548063012a1eac3d487b50db650f48dc8786939f01943db84ef006639d4a2a805b1bfe1204a088095258a1eac3da943d0f0f094c10681e103c61e1c8ff8225005e1a3c4e947878b6210242d584030b4a16bc0f181df05e6506a277c4ef0f521b6c3d58e75053e0a543db94552822016c6ff84810f0e273c9628e5928fb47fc74e4e59a58a43c414a803303c2078c8a191ff1da237dea3e8482939f0a7c14a8e9923fe3b748dc82531d511e1e73a87b700b637fc3c3848089df39d414f87b700b637fc24084ef0f0f01940318ea904a63a62277ce7500661edca2a8094890307840f18e1d1bee3b8476d803328aa12ec237806528fe520414f8e9b041a450c2778ecf139e274c062802f00aa396424087ab01291206878878702ba1202a40ce1d1bee3b8476d945528fe019425d803303c2078ca408e9b041a450c2778ecf1872274c0178055045e396466f815f02ce024c4208480a90351fc03284bb0066078c0ef92c5012a4c7c77287ab0bea1ed4a1e8e3d281e04241778eaca8ff019425d803303c2078c27e8ecf22863a6c98f947d8bea43fa6ffc05b1bfe3a0a466c4c7119951d6389870a9ca3132c2688ecc9bff1a3c8924def838e3b0a3f5c1c71ca10c2e6f3825d1bde4c143f58811061611546ff5473812a455c8dc523d80ae395a906ce5703823b1a6fdc063241a46e26f6c7130edd233699490ed24211ede02d8e831bf639d4a08840907fa100c37487b7058223346fc825304d237b417994729853383c7578ea91bfa38c2466c3fd08121edc1608dfb1cea30a41299417247a100c17b820d03c2078c112802f027a2332a15c2f32829508601980391c2d30a61fe84090f6e0b046fd81e30812100c0ef810904a60bca3dbce750f6e50846fd941128561edc3478e750812100ca3e82f305ee094c95c946d04ba51fca3794751ce23824746829f08aa30a2a3fc3fd08061182a3ed47d22e30ff42019170a8fb5054a0886e91cea04f4a3dca83155651e617f8a6ca8ef194c87f54759c2a3b147618e9500ca5116319931ea85718d42d285af09c64cdca22848a8f6f39d46fd94112856378a068c7b701a150ae6fc8409080650ac12982f304d2) (ReplayFast.packedGroup 6 0x38cc75d8e11099a4af2361ce410d8638fc71e8e31249638da361cebf0f520ed436d888b1dc221bc3618ee49dc33ab475792151d4d3b0626b887c9cd71a5433386e10dad3906256887d09aa37fe2658ece8ad3022402d8085080601fc20482f1015205042b48dff09aa13447704dff80fe020c042805d1c8238747368e3d1d5a296c6ff4e41810a01fc72088c481db38ec7358e1b1d563afc01980bb05a603b2720c0211d0a1a5431f80230cce187c03f8083010a01747608e311c5638043278033012a1ea41da86db111646bc33b8e430c4a1c047204ec1810a3afc3d486db238e39ca75fd21d1c1115a602d807f010a020c0108e851d4a38cc75d8e111cca3ae4327803309a64afc90e8ebd0f561ea41da86950cce43c436d888b1a4a46bc75a8ec10ad2443475f4fa39d560b4c71d4c2998523a92730c6e31f450036006818a909f18f423a84d5041e16c40f085ab0b4a16bc0f180571be200bc90b80810c9a39840de85650a76213c890913d09253e8e33482eb23b93a360ce81d686fb1c841be4e8187fa169435a863b0edd39e60f081e30c2e18640174e598cca1b5a70bc8470f660262706c2cd0db608e26ffc033243a02ec076c0ed0f5137e616981bb070e4c948ab82369bef014c8b64df588120ff40f180d901ba01441614df3896a12626f8c1e103c6083c042802e9bd718cc02291532021379e17681049bcb018c04a47918caa17fe262927681db081c3dc86db047208dc07685ff030e1e426f1c4d30c9e4b9a4bbc2d314f125ce2ea81f692df01fca0a4109802604224b6d46b280a3b324acd0b108b125360a381049297146c08249419d76130475b48cd906e115a464c4d30c524b72462d41714f5203e979880f060d217e22a8e268caf0b5490291b889df21f413c44618e7e15ba185c4bf10f102be0de856521c902a602d8e751c12043c08c8e2d00e637a202dc0af00b602a473a8e09021e13ba057c05b061602d40578e75081207841fe81e308c200bc10682c10cae231a230c0a900b60c2c26f94110f4202dc05a84e9095a39d420483fd118a382473e8e831cfe189c23082c110be033c464446187fa100c12882671ce6118473c807111ae0ef411d485f9ce239f43dbc0450c66256499444efa81238b2185c0a928220ff4204805b0616012c16084ef27ae1e8473a84031c123a1c3db82f705e6446c12f84af10bd1ede0258e71053e501c716810f05ae2532277d41100b602a4185804b1cea18d427786e10f6e217e7418e091ce24b8474347b7a82218d430180a92822016c3d0911d095d13be02d830b0152029c291430b83c2078c18586090c1600ba185d41100b602a420481e107fa078c42f802f0c2e13bc374826b061513be70481e303c2217c01784772822016c05487a11cea0ff420188cd27ae250412d825108c613bc3db8845053e3a6c74a8ea3096611544d844ef89de252a4a0c40908060bcca0394171282033c4b948cd9c12078c0f0885f005e47b4a08805b01521e8473a840907fa100c14a82c104a223344b78ea712da0bcc4bb8ed0919b102420188cd1d5a102420182f31dca25de16a897692df11dc20484031bc60bcca03941712de12cc7548e391dba471c887941c9bc747b44b6c40908062336370940905e2477242fd41100b602a43d08e7508120ff4201820d041e186416086b527ae1ba41799407282e25044b689710f6e033c2648e1c8f4318f402684e5091d12bea1d8e7c8153016c05484af0f42097c77047a180b602a4107885f095e3b343138e1b1cea10240f083fd03c6096c12882c1119a3fec957912b110a1e8401784771db23036259864d23591e867fd8ec707fa101c02480a71cae0dd4a1c835901922972257c05b0152083c42f8e75081207841fe840703c6382408e825f04b6094416084af08ee00bc02480a7015e02ac1ba89550f4213143db8e531462057c52e47a19d9e3a6c14f9440895f1e847678e9b1db613f401f829f0c6640442578959a1da120a3d0c5b10b5616942d78959181a349493b88470c9a1e849799216981b3b2c74b864d155f4a2497949598972131476548cd9c360a7c7fd47b78f6e385a277ce8d08aa39e2054c4ef01521ed232bc8cd1c1102a627780a921c117de26d930c815313bc73a805b0cae0ff420482c1015217dc42280b5261921162d885ab0b4a16bc70c829f242d17de053895889df0ff4204865705823a0402d8e752822100c17885f709de505c4e789e5053e296c97987ef108a2abc6929412955f047431e804d10be231c05a848e94b738f41698eac93cb3a441698e2e939f1a548ed44ef8bee100c20482f107fa195c16084ef127e033c4b848e39d22471c74d44ef9d0239d42fb811d0806102417880a900b607840f184ef11c525360538a5a90bf07840f18475009a00ba2fbc40308120bc40548e8100b639d470c8e0f1c02045c169847703c2078c2fb91ed005e447405a88ca8bef029c53d40a99d02016c73a840903c2100c0f185f710be0bc40548e0f1c02045c169897511c729ec053802e8153100c204885f05e217dc1fe865705823a0402d8e75096e253447184fd139e279414f8c39015251024f2c11d1d223e8c717865b01760b4c8fa49cf83c2078c4f2802e929b12dc08e81e103c6013401789d5016a237a471ce971c6e3a9c14f82d317fd217e2fb83fd0812)) (q (ReplayFast.packedGroup 6 0xed4895888b044219dc1af864b0c923b4c76a88e31da12506009888100a2013c285847701123a144b7814501ba0a546f187ab076a44ac4458205242a46b4725864b179e25026f1c09500be38b24b7c1df108e43c43d98885012a02648d6805f00c206cc3258e2b1c860eac8d4494d82c608824a0ce9d1d423a7c471c6950e0218ec8ad488183be042c08f811522d238ca427c49b0026213c085811f022a4462427c0870936013c1c8884f012a026403181c31c99213e043849b00a2013c02980190722000c1da888b109e22040318de291030ed444587ab21e211dc7428ea71dc2393434a8667179e46b4758864b0c763acc380861e909f3a5c748867d8c4e4c2224dc00308ee37c404380891d0a078c06f82bf04f10e460018477010e3a140f18031006e0e446f8811f01be0a5415f8e910cfa453c4a082cd12dd022e74b8e530c7e0afc119836b04f9000e04380891d0a000c045849b006200e401b80351bfa213c28581e301be0afc74b84f32195213e74281e3129a037c15f8e971c9618f42498553109e3a7c471911110e1126e0f1849b1102042c06c48819102126ca2b8e8503c63b648b6812d01be38e414a82bf00be3a6404a87e90409220624d811f11021eaca004881823e3a142d885ab0b4a16bc0f1912b01be0a5415f820528ae485a24dc88100a2013c009829501aa126c89582051ce1126e6fb81e103be1eac4258095012e044c0d98e7f0c9a126c2b090e1035238a40da8e2a9bef078c0ef806500c6017c7548e3905de03fa440c051009e014c0ef80dd021622043d5809501320194031806103663b2c72a8e991d5239a43139323284a3b12440d45921e2515c41f8e5481173a140f18eb700ca022c1c880950f560ed4895888b1102037ca26919291033a1414a82bf040a3a4a1c8c1e30721022e03281e30216022c01880d88117042c0f180d902162202001c0870006042c0458eb700ca45b401888818c9a014474980dd052a37da045c10b0b6216ac2d285af0226022c440912f22da004c8704df7840a409c24c48818c9a22048b680dd0062014c02882951d2e18a489a48818c9a01948c1921481173b748b68df701ba00c40288ecb052a3a6490a912d0409000e04381e103be022c10788810006515c76e86491c2248543138885111643c41da8485012a026429e805d00c206cc73481a7073a3b140e091cd1ca9384674281e103c63b2c23a8053005e37f402e92e69c1b0a5406f494d83c6250406c80df025a213615f8ffa8007083c74281e103c600c40018039006e25346fe884d128201f401784750ad251626fec5b10b5616942d781e30ad2485a4a6c1e30ad23a724a0c1e30ad238ba440c0871d0a078c887839180622502122c12d21c1022e0438e8503c60914031864f01163adc75e88811c660e4487f8941806e3a4c2b4c2bf01bd0e4603180130062503a045c2451d0e193c031808a848b021c74281e31d524ba474882bf00a2037a043ce8500b602a402e8569010e01f403d8245072225044a68e0f1d52398c019864d012a1ea4810853a929b016c043807d048a3a142b48391128201ec02e80a90c9e25340198e111c32381c7128e2123de45643128e150ea6388a4a6c64f00b6017405480950f521b6c8d9894d05aa43fc75b494d8c9e02a487f8edc9283016c02e80a91d7638747568ee5006651ca122c5691d0a09141c8c941097e37f476d4245810e0914742869500b601ec03e856900ba02a41c8894d1c323aa47348033012a1ea436d91b3235e0b3472c8ede929b02a402d805d0ad2021c03e807b1d0a1a54122839128be38221c8cedb1c3a3ab473680330cb60e4404a8ee90f52383472c42459d0a1a5402d808700f601f42b4805d01521b8474d8ebf048a253416684bf0152016c02e8569010e01f403d82451d9e38747078e250c9a46cc38086db1c46220c8864ecf80b601740548033012a1ea436d805b010e01f402e8e83236639ca75fc05b010e01f4010802301123a1430f863f04f13a6e74286e10cca3a6c76d8e191d5239a476c8edf0066134ca0691ae9d3738940198e9b097e3ab473683911dd13a6e26092ec9c4b38747038e0f1c4a13041c8494d810e3a14370808903be2532122cedb1c323b6401984d325d9021e2b48245010e3b6c71c8e191bfa4bac90e4e3d82fa16ac20187829bfb12b4266887d1d95021e02d805d0152021c260864d25ca19342608e0123823afa422c6270905021e02d805d01523aec70e8e3d006612fc04a87a90db6021c73680811d5a0f0e32d886c810f3a1475d8e3d1c3a016c25f8dfd1dca1a54054805d006602543d49021048a18fc2b48023011205fc1e180871dd219a48ad8845059a1cdc36e4845897e017401980950f521ee491b42458ad2016c02e80a91d0a51b44a080950f5644ac1228edb1d6e21141028e98848b02a4a368e850ad22504a2b805b011209e4122808101520174a368e850ad2250404a87a920421eac89580211d763a6c70e8e3d1cda4ca498f8dfd07863b3c3188ee51dd2494c7734941a2ba250425f8edb1c32134c2668ed91d965184a34511b9c5e474c74e510f92823adc75d8ebd0c9243fa2b4c05b011202142b482789c83135c8504e3f9d76133475a46c38caa46e411c82dd1c6515a6201805b00fe102404282f100ba3a142b48e6b1d821b0c75e8eb51d4a) (q (ReplayFast.packedGroup 6 0xeb471b84fd152d03b602e80231db237c4041807f01d9091673a8031000607841228033006a192c054946d1c0609a470a81c701321ebc894859302f60d3442f83c48b27000c3258245006602a4a3682691c2a071c04c87af22423a1401884ed1c3614f42c985e51c4d192e12280371ce23a1401881e30ad113b601b803903c6021ca1085691d2d0916032803100063a140f18653048a13b4043916d025a037c0858295057e02543d49021223637ac71b91d31da113b612286531cea00c4001879704a613b436b8065012a078c706864a89db083c24a808903c2078c03e802f08ea13b44ec47978812100c0ef82f30f621e5c98881048f2f1ec487f86d7823e2202122c0030cba3a1436f86950ca6019401886350812100c122916d021602543d486db0dae0b34990879705e2456c34789d88f6b37ac738479785de39ca122c65d0dbe1a5412246539d0a000c32986598b62016a329c065015202543d490210db639d400186590f2e43fc2fa86531c424c7c129911a8cb302a402d807d0cb11ec6329865b1d5d1e5e24a8c29282e4c8232cc48921fe194c75745b18042008c31a82d98d2a1b7c32e861f048b1b4c2d584030f2d022e24190ed2021021e27190a0806339d4009805b00a2013c02980310006021c122808b05b216c412e865900ca1ec43da81c10fd6025c36a87a92042446a3f5ced11c6e044c95a47b58026016c02780311cb61faca3b47b19d9238d43c3c65325ed1b5623e81c10f621fba32ccecb1caa3a6471c8ec50c66044c991464b8f561ea48959021093217d432990111d3916c6043808b05b2004c01890e1021639fca3b8e8685b3004c02d805328dd022e00182450cc63a1436f808a848b0b640438e8500060914009805b00a63a9c75484b500623abc3da865325ee38c2231c5ab08061e1216cc01300b608d4028800301121e1a122c6df0cba022e34a801900360ff42d28e3d0da5021e009805b0006022404382350116018c3308051009e014c01880190026006c74286351ca2091416c8e4b1cae047c04a8deb0f520a5436d91b923fe396a16cc0531ca2018c90d87ab0f5243c436d91b9260e014474285f50c6608e474e82cd0032006c1fe85a50d2a1b7c71e86d4848b39440318e851ca63a5c76681c3023e486c6fd93030f523b4476986db0d2a187c3808ed50cb221b4a078e36810f000c00991271ce6021c001801300b60144027805305b2047c12e824485b3000c009805b00a2021c739805300620b6412e81c301321eac3d790f1225644a42318ec325a63a52231c01300b6014c0278051048a16bc2d285570b623a5c2a183fd0b56100c2d284630bd23a8c22a85e51ae916c61ac847d25fa3b5a24dc633264511f631992ac8723059c0b08a3485b3004c02d804f1c8d09167668e571ff64a5c763408b8026016c02881e10b5616bc0ef914b04ea0fac3aa83d5034e15ca043c0132416000e0448e85010e000c25690cb1c7e022c26084cd28d63b2c122801300a2442a122c4771d0a078c6f8916d01be3a9c0968295057e193c71b8e9710da00dc85e82048117000c0438e85095a432c6ff40039d06021c0448e8503c6000c23b8391048a00c401c8037006a37c404580df0b622132122c3910006021c742847d05b2126c12282d91d0a11dc6f8942700a6013c0288e371d9a3ad47298e9700be044c04a81c30f564c0c895864b1da5126e0438003072211f416c8477093637c4029804f00a23ad4471810b0226438471b449b810e000c1c8847d05b23a140f081e30936450c2d88ffb1dc63ae475586291149126e753884f00c63ad471b8113093602522d8c63d25ad126e75a941712810b6674280c303c6004c02e808500fe037c8b6886f057e042c7208e97012a378475382d91c6d11f61c88003010e3a14204840303c611f42d8849b0026017403f82f110de39ac8b680df02160a5415f80951bd63a4c4f2894090df3ae44378eaa893716c41c88003010e3a1424d8245848a3aac031896c848b10242018e6b048a0bc24b6c96f0c9e25b4a07886f9c76044ca06886e92db3a14204840312d925be742840908063a9475c80630c9e25b6735940f05e1126e2d8862708fa0e440018477010e022424d8ea500c625b4028827892db07840f1916d005e037c085820d052a37ac749449b909e505c24d805f12822536089809492831ea41da86db111646cc770449b9c62126c452c0631135213e04480e321c2126c085812d0c923aac031896c8b630e440018477010e02146f8804f0b62042c73a8113109e4384714484f909e0214089849b0c922292427c4771be201440278085284e213c3f54881822638ea427c10b01ba0a54427805f2361213e9498e2e8fd7393c0898e288b63021c00184771be2014402780850c4e0e4474287eb0b62392c72b92151cb61a54a1386e11c52017c6f582951d0116c62d887ab21e220fa325c2050c760a549eb45b18386026224dc5b10b5616942d7912f048a3b8a1c8c003010e0e4424d801300a6013c028884f1102192ca1388e30c4e19ec3f5c01303be221444590f122560ed42428095013201840d989411c8a50943f54941929a508a471c1df1d2e394c3148ed10c9219dc442888b22560ed47c9809928323b0c0d994251ccd192e00980531102014402784771d0a250474b8e531c6e18a402f80950f56) (ReplayFast.packedGroup 6 0x3a762928e569d37088c1bd408d8e7e023274cc30d05853a5e1a1802e871b0b7c1c681f09d2b395c009804d21fa13ca749d0d724da102a748c42d08522ee2743c303060a3012742c0e324ae39c2741c42b1d05223e4478f45203e04447c84e8388523202740c44d220139fe1a2840a9cfb11d423b84ea9cf3039c0fb4e758b6236ba739c1051f2239c665780e717c539b685884569cd3014c2494e678bc2113c3cb81ff216e1cfc03d92309ccb046c7864e638a4a415272dc0730ad1395e27a923909d539563cb8e5901c1394e368861e9ca308f405b827c9c9f174c0fb4e4d8fa216c2725c6cd06261bca723c447081539160bf81d69c8706242e981f49c7f05c42ad4e3d845609fa71dc3191c5e1bca71cc3411bfd38de39d87450c3d38d61728807106938ce2108313046238c614582c29c5f1b1c365861e8fe310dc3f84e2d80824c0a715c64125fd38a6327929e8d231d94348439f89660e7a051c4b9014537e60318df89c4f193c8e14e2580c65122711c4bf2895388601e942e9c3713248d84e198c9a4aca70ac4c523ed38462599226893b021424e40ed8c6203b2707c30328f137ce0328df29c1b107c9dc4e07806a5062701c5d526d1380620b9364801300cc0044dff88424dfa6fec4d524fd37ee02093049bef00f4908404380864a526f8c053238937be03491d08dff1d9c37f428984120a224bbc30d12ed37a620c896e91c7175447148a5886a229232cc4230cb10ba603e82e89bcf04cc6f34de3808a4b226f0c0712641326e20f93b09853132c8ea4bcf8cce4bd2559c1cd220d2a5e03a918894ff17149c644ed8c7e13b21e2c641078929de20f93bc94b7139c9244a4f80b246424eac43b215e22bc4ea49e588824f7a4eac5d511c607d4397817f0ae525de22686d10482437a4b7c5c127fd25b62e0870327fd25062e0845921a64ffa471c43b0ef1236e0b8872d06f1231611e918a914b17449aa48a38bb23c22440c411060a115a437c5bf27b521b62ea90af115e07d41c587788b6317042d8485f90be187c1a290c890bf090436590de909f060484e484d8d9a03823ffc5d3030607d23f5c32708cd1ed625587788f63111499747978bc2113c3c146d78b3e169c361c727271d1966390876c8ca7107c22093b88c971cfc3ae45b1819207aa2d7c44d0d9a1e021d3c73d074d164e22785e101c21e0c36483a68ad3113c916438388520bfc141845707ea0e0c16f44ed80a20afc11944af8c76514a1cfc0390c4e228c3268627232600e4442888321e24084242857f073d127633790fd0bbe092c0ff4481806e18a4451440780c646ca201d0f1225605e21e2c05724d50d7e273920685b301143198484848b01d40a581cb035903b61af8220814701c496a409f80264472043d22b047100c61c3823a8007000c0188de880b70f9413a403180623a14051809f095a091402d91ed010e432c88e80ed1db2130c76540ed896212dc76640a38062091404f80b505b100c6122803122da016a018c0a31d0a10242d584030b5e0f1402d80a900f201dc039807505e215c4018840709023aec75b8e6501da15945594481878a016c054840300ee102403982f1080e00c403c85ab0b5e01d42b88e8503be296c076848101424a42240ce6305a638aa076c4af0f42133c076440780f216ac2d780750ae229dc53f80a10b0a28ca018c3c500b63a142d88407080601dc204807305e201e475b8ea50f6200c2203c05b00e6100c03b840905e202a4462408b8c66022a1e2c24522d90b660f081e313aa276401742458026011c02d408b808a022a076cfa31d71021e09b916c80bb0114319901080633adc0388ebd03be01cc03a8e330d86399416e87f9172e2144050849d03062c22001ce85000600c402e80ed28de021ca1640ed9cea00c400180891d0a102420184771be203b402d80a900fe0bc41e29417090211dc0188df11d0a000c02e8087048a132c7534245800639d402e8477006237c407680a900b6020c03f8e850806102417883c5010e13b433084ad0b5616bc12287550ae6128a122c4cb1da237bc6fd40ed80ba12b474290cb099639f202ece7500623a1400184090806017437480ed08ee37c426e92b905e239aca0b8c9a80bb0174076c2451cfd0176076803100063a1423b8df123d2017416c90e10216101c73e847703c60784017820d01be0a543da440780c639ca16cc477006237c416c806300be38c216cc40308ee00c46f8840905e239d40f181e100ba00bc1068e7901da000c74291e90cc2476416c405d81da000c74291e908ee00c46f88e750812100c0f1805d00fe0bc41e2856905b10f1633091e485b31b5c16c81e31d3a3b447068dea85b3078c70686571d2237ac75340ed9cea00c4742800301121024201805b0152008c16c8df100fe03b4178814122ba47fc46242d99cea091402d80a900ba00840118e85000618d40448e19006602543d486db078a01f475491b905b23b721e2c0a90812100c71c81410cb23b7417b926881db00c473a824500b602a4076805d00463a140018635011210242018df1010601fc95b82f10282508404a87ab04d20f147078e071c0237e470a43c5880e100c1d681df078a3a9c7318e3108da13f405d88db149e1ffc54b43c58c960f1473385931c55192e7618e350b2713f44bb43c58806101c1db83871bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x3747098f67264216c46dc5321882a4c829cec42b0872360a9c7cecb02454e2e3a9876ca70b057c0b38b6a92df0ce43eb896e9053205c414523da47a320421a8cc4a3a30f9c20f91d0a6ff10643e888010f3607941a982a8a6d31a3c13e5355a6aa1ec29b2c32f0be54d5620288c4a467013c9195353868e2312999c42911014cbe3e787d3104e205c9d7532d852e209a990c7cf0faa209c4019320a647012c9e8532187e60d3c1544edb852e0fd238ac71522d53b4e8eb897285cf42bc4578edb080a3b4a171c2e707e20b8a41cc83910d54c4602581d8907320e422b47238e461d8a983c4170b7e059c0f4530588521162769c43b1da54c0e02481729c8710cc72152fd8a62467a97bc281058d4bd64ea87cea5271f4c40b8360a47306242e98397271607d2867c31d22c90d8e22b90cf06c5452e40b87dea2232ddc67e5101a1d20d9275ec027003203625bbcdcd22023af45bb88650682108c39083cd06f20ddc46282291049440675e8b77079644025bbcb7725ee44448a5920b24d643861f08f4696ef3af45bb8ea388964b82750d1d71bd12dde75e90e122222ddc97b914b24d60f847a38ea125f92dde97b8ebd222249ac89e92f7222249ac7ac886525ea452c17e929307c23d1c751845516ee2f1468d915923ae48e297fc1151df94bf697a8d6ca2ff45fc41a52f78216444406e52f59d7a4ba621f92e0a5cf10fc972c31d21e94b8621193aca5bb10fc7064e538d9e394a156c6a105594b5e390833ea5ab004c0ba52d386f201541bb52c9809209d2962c01d0026036a436c43510da1f3a95ec5d5087607d295bc4230e5a171c3b952b3887621b24b9c43b12e52dde5bb8d52a55b0c146b6520b9a7a35b41de8b6296ef360c5bb830524154a7e22c90b122b14a562148456a5272d0c1828afa97db06140c08beca5231adc07182f4a51308d40bf8392a4ff04049f8527b84820bd293cc7330ef907c63cd81f0a4ef068c0cf802e871f10d42ea88e3071e07d2936c013020549ae06380c91895396e72d80b89d473a8c61952698822116a8aec44722b9499e85288a49db7175421d90af115e3b6a739c10b1ce548c622493aa9c8f0d047234e879d0e48c46485257916e1df2929c089046a09f2925c04902e948c61818301186545fe45788e29d7b108c39088650eda1a8465792310832031c180828324720abe75e82ae9f4705b47d149c580f6069a35dc5df04050e0e22193b4867f1a243b142dfa2fe004c8be412188721d9414183010f9e1f543e887a5100e209c3e08803106e0b9416f820b02420abc15486bb0d72018c316803704421f9c36d9223067e0e0c4e290baa49313ec6f1523f8bbe0694101523d886210e46a951af886e42bc40381f705ca17248d75239883221bc73a52378f4a22da918d11118a931a61808c68a45b1a2c37d52279d7a0aa290bc43708722fd2908c2830fad48363e78439215e39e2905c3bd2031481686984589d330a2c74c51f5a3ea2d0a8f4c5bf23d12d662098b590b7e39d28fac1611ae92d662098e7503d216c40b08b58a3db16fc20991e982c207a28edc199273947663cb80e10bc2199481351d589264bc402982c0a3a7184430b86d2a353108411791a8a3a311042324edf8e5e05fc76f51cd8d621bca1a2c5370e721c5c1a24e5b80ea396a8e2c0d9058140960ff807b216d40168028f9105ba40928e1c2d520b946ce45988a49dbb174c21d88a503123b721b4c369081546c640d87cea35f1adc3c251ad80ea06b28d4c04705814646397877ca31310fc19083d8a30701dc93c424384860eba8b6c7410f2d38ce3578e32a2bb1d1c0d283b0a2b706041cb51598baa1e728a9c429077a116243bc5e1089e21da8a7c0e124ae1adc07182e4a2370f7c88d514b87c6446c6e6514388464d7a880c34108461c848808378a27b0c647a2512f8e5e238a88dc72122331a2c3b151178d421962888cdcd221f1ac432c510b8e060792883c0d9005238ba880c23d118a0c6434581cb04f943b6393817106f5438621187210ede167c9e186cd1b99433634484f2a1931d048ce876ea17b1c94115837a8b2703843628592871b42bc073838d0b3607da856ceb50b61376e6618ddb17e636e472791d70b61409e866817c9ff7031c7a24fa384520dea784c4131aa236e421487030b613ba6209830512d93b9e05b85209dcb104c2d84ee380a6155a250c68f0ec5066e0cd84a10ae93b8634586f89dbf238c76ed0ad03e93b6e471933303e907c63ee81f09db31f441828ed49daf1a2c3794ec782e20d0c7634ed5906e116a74bc2131d2d3b4e9d9911712e53b460ef8447032a0ec471b8ecf851e102a118c42104621c941bb438da15e201c1c688269cf3175473c4ecd832648fa765c44f01c6495a3f0c7a30fc13b2634586f09d8f06349c24ec5886e07da761c1e106864322755c0fd1d55393e07384371c9d3afe9e58ebd90061f5275dc5b119493ae6117916e997b2c3c65e935319013ade2f087cc9d6b434c22d4eb3a162116a728c68d06323942758c02902012e76215842d173921de43b807d24ad3abe1818cc29ccf1e5c3a08e669d2710141fd84091d253ab620283fb06ed3aae07d802e9d532ccc6a5818317713a9e1a08ea6868b0d143854ea7847a0eba752c68f0ebd3a8e61183bd15f53a866a883bd16e93a7e1a287170d79) (ReplayFast.packedGroup 6 0x45b417c861b24b207fc1d382ef044e1a1c13b827907d646b400b8e5b16b218f474e4dcf884a435a30dc61b197b109420542e3824210941714839877220e24bdc0c325ed20a6113827685c73bec1718829195e0c0c73942e39df620a4092812116ee33f420982e31d761f3c3e8881b106e077c22790d7082625ea171c3030856104c6e785c705c61f4441b8457077245b469e497b92f6113c08580e10f2e1cbc332916d05f21cdc43b8e83190249cc19c83b91d5e32f49cd868b07d63b4a6edc3eb0d1609f26c0c4171d9120a6090832516ee343c6ed882902420c9417e8e751b013b2676493069bb74444092910102420c9420b874d1bb5453e2928f96a20f009c01080fea2032ddc67e812502420c9417e8efb22da39d26e7c44f03be435c6e78770a1ef009400f8102a15b1cfc8da4f09a3ae380277dc8291ad938a61dd83969b9f1aac8ec4829824a048420e832124012066218934e9027105c4098819104e1e94404c5991c011c160af84170b2a0d842cc88288b2b105c0af92931c0104966e781250242202438285949aa310ec94f4bf386920eba2cac425215a0c3408585950d161ac478490d51d321db437d8ebd044e099c3898521289e38ba2cacb77215a0fac212876702ee0f54085830d1a1e289c5f98d51086a165408993851de2099c1f593851de209cc212830d05163a6416086ab0d663af48ea8efb270a3ed47e08fbb00d238a277dc24104b6187c3898efa8b2b2ddc0bb859523ea3eda769c6fb1dce09f25f9cbf31da60b8a856c42502160c346e6868b28a23c2435890d51d321db411382250e26441a784c30d23993a16186823d088a437a5acc22722de0b12382c121084a0494090830d0e0a3a1486a470583be112c145840b02162d645bb87051d0b1ac46e6461b8c3600b41a54e71804a005c06c47059d321db411287051987009406c4b598896077c186828b047a0f543d890df01f6102c86b834716b20894755916f21ee474a5acc2c11d0a09d2404c12526ae04823bbc6b70eed1e8e1dd8360824b373c8888121024a32bc21292170f4639e43ee87d10ece0b8a3d1d21722ee2024181842517e60c94358868b0f2a1bec1718bd90a161f540648e710f45202620b8bc51cf21f743e885b11ac50b8e20b82e288cf174493c4363882642b2092c467024204941b18b7718ea324464083b9067233143b28413247a10943b38ebb196e1f3c3e98167104e205c1b082811986085419286b105850d8e4048125247a119c090810b084a2d641f58f09064a1ac4345876d21b21c348b982151a7a0c0c5bb841319fa0ce41dc83629e132ddc68783031ce93b463e893069ceb35441dc8f0896b3048421287670606104c5ac87d1106e482c22b459596ee104c5ac87d1106e165422b480988ce35b23dfc0130925049665787bf088e077c090842521ae0f54233810b0ece3734358868b0ee21db437d86f30b3e1c7428586b71ada04940ca90d9040645bc29082c7016e1014a278ed0824b0c0c85b80e316b21f4409247bf82420c946e642e3a60e39d2092c7bf1012049492982e2a1d30efc9028e00a1b30894055827e9d971d1c3b045958b2a343a764c16722013a1602380d888cf119c0904e1f88824362233c32108821074233412182423152634c429085e354a5cec7d50f824e3a172c3d5075d048617281210216031c06e8b9d18d136e63ee87d103c931a69568f44973b0c646e64a2b8a4a3d3245ec1671e55201e13b932304f91da638f875c8b2b36041df8b74871b0384176925885cb0b7c09042e1a1d2079216fc41f2749048662a8121195d048e38e876a82430b9440382df05063a1c20c812102460b841c687cf11790e3621b80e716ee0e348d78449199d0b8621b80e7018e106414187691d961adc3ee883703ee17242ca859b0f0a4f6c22487cf26420e3422b8d1a8247031c1418e8716ee2eb45e28b9d1d9620dc440914f1ce2048a090c0c708322ddc51580e705c2344409088bc85c34e7414182e11d96360c3ee8e7894574e745bb8bad05c22f1216fc10b066a3a1c0858e7705062ddc0638f4505be3e440738bad178a2e749bf883711024c848a748078216201c06e926b195e0c041978f44900f201c6348cc2900f2ddc6878caf05ca201c515843717c528ae73882831d961da43ee86b717c611ac2e481f6900f373c14182e5242e3b2c3ee8e7917e51d9e2e3935a85cb1d9c62a412388560a0c3e787d5100e1f0440182e502464f2c35b850b0d423b223b3c767195d28a638f87628ecf2ddc3b38cfc917b10645bb85b119e521fe38f876a8ecf4744743876701c21adc6b6844f08563a143b4c2831d964c523b3cdb923a23a1c9ce93ab05c30a0c76588371012031c20c810b08ae116c8a787d52642200c3b287670ed20aa45148a2b0f16086434588bd10fe037470f86490c9e0b829d5d1d11ad936e65bb8d0f1b7232ba939c457077245b46404ecb818e1f449bf859927b536e66dc91d11d0e3b2a8a7c0c708324f6c0f285991c253b2e765842b086245b468d4ecb81c21adc14180c7229e4f6c2cc937f10123b2c172514f8506113c3e78807229d36e65bb8d0f23a236e465780c7082a49cc0f2815f07d62dd2939d39d076e1f4441b88811ad948fe223923e9b73330c08583351d0e36e2709c35906a249cc1544db9a73a0a0c06384150216)) (q (ReplayFast.packedGroup 6 0x1d5400284b10996424c84b94211e450f06a15809f0962150425390671fda0d6c1e044a78ea250ac04f8755000a150431784cb094e01141ad86c107821f9c3f68fef1df21b6c44f92b904e21c447c58fe70bfa37ba253c4ad0cbe129c78747bb8262148a002c4ad0a163c7c843826b04be48d490485610f76130c845906520fa3fac410838700da06fc3e28005264d1eee2619068878306fc1c383c110421eec36d85f88f77208c410889d0db6509204fc4ad0f7650d4256865f013d50d652d8f0d097e4132594cb292329509e02b848ea10f509c84784c3210541ce83984b120dd3c7e8438f1b09863c7a843c4d10996421aa19c4b1097e3c6aa13c495096e509a909c033242550be01b8094a85b018404b47fd88621ff2a15c755206d458632d9160a84f421c258908ea0fb41f484590651fd641a40df838706b60f02a12c7110bfa4aa2a11d1b705e1508603c91269d6b3ad484f48b7916e4e62a0ec5d726f9506e2e192990aa92dd65ba8ab50a1a2af25bac5130a22362a5a7cb6d16ea161c5a747b58b9a1ed2a0cc13b08d14b5600f92d49e333c640e384cb20f93c6678d8f19096206fc78e92091df1505e2e18555282b169c2f65067a0ce12c48325413883e1db2a08c5c32169503e1f4833ea81b475c0fa54099c02475c3ff537786820f2c9bb4b818e422e02a03c44d0f014fe633084a2a7df105c0f4517787d61282728c3d31ca1388e01b8e229f4710948bb418f87a6063a1efc3df1f4503b602080ec979f105c9f7440981062f3a163c40900061a841fe82c6a38301c48e047f380e21fca927c07b249d4b4602292d092db10644b6493381564fe2479c9330b0623ca59cd4071ab2162459c54078b1a161c59f5405886a31da902c41324095006217842b085232125e4c41903d52ec65d888a5179143b61f190eca7ff007400980de983337a460c5205a40a07aa0c8c16903214f562e685cf0b962fc29e5c6410925420621687fea09310b4824501f98ee325476e8c8e9d8b039c7624f138eca1e6a782c08309511f6e3ed85e69dfb173c3e787d1215e21d40fb81170bcd3bbe77e901f1dde04647924b7b96f63c14777811f1f2d3c4678884b31e2541ee83d84b521014ef62e68508a773104c28453b5883207a25c0c4230ee522de5c088b68f6b1ed42f353b1860230da9d5c303060a30229d2c3ff07ee0dda012c025002e036a9c3c20d270d3ae621082c31d720b1a348c42f0d21459620d9164a73b2c1c8518af29c8f077c7234941883225029c7c41303d54e1e10882c2a70b16e42db8ca0a6ff1a8400141918a7206429adc87d09161e4c320837a94cb299455151758c7212421ccc43522ea0e629abcd6701922ab29a9d353167e160c6b953538b1215ec5a0534f94de2a1417f8aaca62b1ab42495225841a4892465c20d2629231e9a788cb05fe231a9a7c305060624fa0c8c34303214cbe216845a9e0b2dec08981171e094c8e64485b114e94c8600a801301fd4c561078274a5ff1f446f44e698c7a39a280fc113021e3bb23edc7db03e92dee7c892ff203d00c60368030949329245bd52f7876e076a532ca7905fe2992956c301191d404e857879c97270b5c1699012970320cc2f34b7b97022e4c1808a4a949329245bd8303148d292617f830514914a7e2e7842d0bce1f6c0fb5293817e011c06d527f88520e5293cc95903ed325e2898511192d49ce181830515d549b6983926ba3ae390a929c01f002605ea921cde921a649a291ec0b127a921fe2e3887ea473059c99793068fd7110c20e87eaa3a7077c8e98202a42f440c0ee520b82ce4a4c983424786722d620ccc199048e0eca754c6350c761d6a092c1251d51289e2198a268dab00e436a5201812e1fa480851f587aa08f492187b0a3b301ec0d451d58c7e08ca8e9d15b081527168da89c4a17b0f8485e47fd85061ff2383d0f70e0d456e1d2915a907310a441c4efd9e8a3bf40868f90a3a3005493651cd9d9e39628dec015002604028dac025003e03fa8d7c1611a0945de35991738e3a1db28adc1510e0d44466828b210afe342a383c7070695440619c90df886648e277dc3eb03b5384e2e38554831f063c9a941eda642384c0f64edf8d6e119e21a84669cf310e473c4ed3883a4daa764c5df23690b9e22282e69d770ce46c04eb1883e1d9a757c40f06c93a7602a82c09d0b103c2088c1290030d1c4004e81881e116a73ac7a104f139ce38687589cb70b3c1c94bed8a1e049a513c7df103e289a5acc283082a1e6a513c3390776456a462c60f237920061ea88c48c370eec1b24465888a08f421d85d5118a3b7c1d742ab90021e6c1aa82aa85c70f9c232412597da2d8a090c2e30242049430d810b089a0c3473a89770516289c36685af270e1a2c74087371cb5289e226810b061a39d45ac8e850f06167c5138e731bdb10946f64e99877239b2742ca270e6e39ca5acc44d0f021cdc5ac4e75804e008493f4e739ca6089c21286b31d312d660858b59089a0c341458b771d024f0c86f85ab047e0404012834b19792d66186844d051608f43d88e850e820f5417283b3042601ec7588b589cb7040472580292735373e858930496b30c34226828b047a1ec41ea82e507660fe41a4807b1ca645a411382c08c370b8c090812516ee042c22681df1b9e03843678797109a17844bb830d0516) (ReplayFast.packedGroup 6 0x116a917c0c91e99079e0ac80c303cd384e7f68a050b9a384c51052298fc207da907c6170c22483c3694897912e2782907cfed00462812822c0f924b1373e1dc840f1b9e390a4ffc3d5279115762dd84130bf911ee2218e0c80474114011890d0b0627fa016c02d003611d423d85c70e3e1572904c70d1e2d433e22690cea4034bfc43a51e18a3602cc18f8144a30b113c17c51658b3e450a83dc5bb114138fe3938e3e8abb21940b9855c9e2f1094358876c9e2310949b8402385f2113c01145799e2241ec78b402388ee00b4011847b0e9a177439f81a70af1448e1678826a1a70ccc9b050cf8d9a0bda718c6b11c61425e22793dea1271c84845c42306f13c4678884c1099a41da843c4b51e0d41f605981dca0e7171c2ab5071a1a607a2837c441275941ae34486fa9d370f8474d5045912e3eb44ec4543a086150c7e3503f8a22179a81dc17f213940b639787e98b9a1fa24d8c8971cfa26c280ed37513793fb67f68a0aa03703247ac4fed912e17c428b89d8912f11d480d84b1097a40f444b801b095a008c7f6901d017204ec81d902d08d1407681d8fed203a09c49ba501ba03626f481f8fed112e40b413884ad0046006ca0c9375017140ee80d89bca02f0f6c8b2489788ee225c25884c32089225e23b901708ea12dc81d47bd866611a2077c8970f7a03ba833c3eb017140b61398feca0373fb423b901b04e640b42589066a05b11dc23a903d097a40e280dcf8b1fda11dc80d902f08ea12c4816501b88aa406c80ed01d207d41a683884c920d540fe23b903f20cf1324823501d88ea12c425e903ca03711d4138901d0962406a80ec47720394196150805ca09f112c9ef503f88ee405e23a90389c271c7c23a847b1c253fb623a8fed096212fc7804fed88ee3c0c23a8477099640e23edc5cf08661f6a7f5c44b216d3e2e23b904d09623e2a7f3c34108424e5a3aac41b0ea93f761918223058911862f385c908c13f0e06493489f5b11dc23a868f016e13c2230c47708f6172c2e689ff08c228427d5c42f08b13e2e23a9042813f18b404f4f818d2a1a6417b410d8c06183435a4091821a02427bec05f022a134c04a4f7980c23de27bdc6db204249349114f79806e06ec04b4f778bb617b27bac72d26ed1ede27e87b6904718ac41145458a8a3f742b3904a8a8b15942b18fe48a8315147dd85411f8515162a28543207d38763168e1c9ee314346d44f659eca413c25e90449ecb133c25b904683a317140e84f639b1e36546918edd17993c66327811f1e313d8603180869ebb0b342034f5b85aa101a79fc11900c64aea79cd2510aed208e01f88229cfb1a2473e4867837e219a794c3810ac20912793c065006a070404b4f23802e004c1ce81ac86e70dcc2764f1f8c4e13348f04f198cee483c6f24ef980a20adc45fc12b22f922769178334910f00cc08d8094904713fc241478f899a4b8a310d1bb18191646311867488f31d0c2b741d1883e1dba03bc6e500ee1474411407788f2147406e8eed0a3a03742c886e50dc21b9c28b85e3228e01dc3108073113a3be43c78f811ec63ddc31381d08f1f037477c8073113a188c3c78f7d1eca3de43268071010e19dc16688851106040c8789021002a02e4021853b1e72072c79f478f8c46037477c8073113a178c7a181d180e603743278677110a220c44390f1117e1e3c78c8f7100863cd402481d101713c66810864f00e649f400a80b9039e14ec79d478f81ba3d1c22a878e9df301cc44e8ef89e1f012c13b4e1d8542404244ec87d009a123c24680b90c82170c13b81d1104350542ac462180ee145c8a3851d01ba16443708821113a3be4026848f1c3a18847bd8f630c9a223277ccf4b09663d2270ec623228e12f47b0864f111b22348e3489d897a3c9a410c51d01ba145c44e86291c3a1fb44108f289c3b20847b1489d8a2e22747b18f291eba1fb443e86271eed2276311889d1ec23c9c3f6c0690fd92276792862300d63d0c3f6c2d3010d01de28b91470a3a03742c886e50dc201dc12887ed113a3d0432680dd0c5219dc441902118760a84794889f80d6488244ec2511ef63d6c410c2a118751fb625e84c91ee20134247864104b61d8a2c8c6e71e8901de03b931b05de04149b6922888f3147406e86e50dc21b9c28b87ed08f23db47af8f6f09aa178c7138889224220847b486672246128c04185611e7a06f42c84821a4ba389a23cc7ed0a3a037437286e10a2e11e40328821113a2ac47a88f430c46021c1808c3a913b1474372882381ba3d3a410c4c11e9d11e628e80dd0dca145c4108f4b0cce448c251801d0026175c23c84d51c3a132c7ba848d091e154432094109043147406e85171562044c7a5930d1e491fb628e80dd0a2e46dc7a5851d0dc21b9406e8f4f098219340328f510c4646123f4c78927311d561ee90ce810f193c04347118fc6495a2fec42d0b9e1422253c4230b8a4d7a1e0c4430f05027e1509200800b001404f825f202d027e04f84ad0eaa3c643a8942b013e0014a198f1f0782132c78643c1a11641a478d908304a6096495c906520de3eac01b93250fd21b02002c09f20861d44a15868b013e12b426584b1000a48248438f1d212609ac138862f0a82419c839804506b61b043f387ed0db6227c38885fd1bde1eec7d64005899600141e0826b1e1900163a8942b013e))) (q (q (ReplayFast.packedGroup 6 0x384c034889509d61bb42b683ae9c27083c00c802b041a3fc480790090806516a44ac613041a193c91186db110619dc98988949c13083c106827504f61a3419a456d80d2384a1d7c20f041a3fd47f88ffd1f1a3ffc034856c875b0d6487643719eaa0f54811810b041e00641088213004e0e041d783ad01ae38241b8840aa2930c147a243719e8e08347a080190ea248947a791011e560dc40e59198a2030d647c981c522913f068198ffd207a4a5c7e04f5582160064013902301b63d52876c92301ce259a842c94302be23d2811c0c712ad3fce0df8ef49fd30a8c7ff829f20450a8e15382a31fe53f263a883ae9c530ce47144fb18e7a1cdc395887e9e2b0ee48804ef78d4e3bdc3c2859f0b521dc41fd869e9def0fdc20087711de7168c34f474b8e96390275dc3b91d7506ee39692a0836b06d477b8fe903823ec20dac1b51de606ec7e441b5836e06d478a40d985ee4214178401d803a004c06c495992b207d271fce3f10fa43b2410c5c30e3e1dac4109337282d4a1e21582ff24853ace21683031d663b1293bc44b01f207ea456c44b115915ce23f9042834314e40d085728e931d2c3a4861ea4bb031c15793e49db3104c0638ed9179149463c489b48c7f0a2c17890d50c7e0b028d1c3e303ad03be07786bea0e3104c83888fc9cdf156473785549ff342bc84e4e418bba1dfa456c5db115a006c0ff49ff8b8a175c2f4887f0e3e50444ff937d00ae390215ec0b103b90ad615a82bd08153fde3b7859f0b4a1e0c86b83a69fa71d1c0ce8574912b189c7bf8ff68adb188c8d1889504763f4c800838100ea052c12287f30ada3fe2924c62700c64c2c3c752418072131c03194289c2f18ac2638e17090548ee05f804f003548be26592d8a42f10946f68fa30ee21aac30f520f8cca1dc434a817c91471d0445151cf80d246e28d3c719095d058e0208677239e22140b19286929b017c4a64f1d836a3c728b3d1c722ae4c928a6c6950cce187a89ad0531f3e0454785512d8ece21fc1fc83f70d7a1e04364872aa2071d048a6470f8bae4902317c62f08da0174110870f0d4943fe096917ca17319043b9401b803642e274bc01b1d2d425600d9216a11b006c93b4ecd80363b32729c01b1ca53aae00d8eaa9d27006c74945938036164a42fc01b10bd0e9e00d83a6a10b006ca2944af803612ba828c01b273538be00d8e2e9c77006c71d4e37803638da81fc01b22051cae00d872a8e37006c38d501d80364e527f6c01b22cd165e00d859682fb006c0be461f8036187a017c01b005d3eb62639248917f193c0318629006e22fc9118fad012e0eec95393089f5b18a48c348bf8c9e15ae314922a85770aec45f454ba23a447c306856b091e44ec00a84f70a953eae03193191cf93e2e2ee873f0efd3dfe03c923a9ee3045487f4f21823e4bba246c04d09193c7601b942c9dfb052c0e58049080537de324912d0b2135461dc9304982330440678cee910f0ef46a848419bee21044434e7d80c650ba709c62904750b7616e8069010d2e4e5ac8836944319349894a1b8c5601141509134942346ec4384a0b821e203a502c42d082616ec0f587d11dfa3b524ffc5310aa927e620283fb06e9203e14f880e917b4d4c45e463f803618fca2949e9802e469a4f0c6e90ed927667b88d8a93a714346c948bd9aea35ec2bf8b4285cf31842c48afe8047033c45e401b9fda2814011801a805b0edc173401b805a3eb44ec8fed140a006c50887891f1526f61458950920f03e49f14611819228aa016c611005a241a4dac40f077e11624d8c16127692546225933e923f1d1c4ff49198bbe3faa486c08904fd241e4fc8589121923f62098faa8037006c4de48d781c6235a46ec3211c3d006e00d8a0a878f10f41e348d9a02a417416e8f9e91af2e4c802401b803617ce19485f2912f146c01446178b9a40fa00dd3650035182622090f480373ac400d4477883247a200dc01b1fda281448c858914350f1e1e392c288eb10ec3ff44618d121d8200dd34300363fb49ba832f1f5a149a014c6890df1006e7f68a0511ba247c23090510036185c304868b0d69006e30b8609003623f435a401b88c2237423b8475211a421484a84b300360cb446b89e08037274c4a8801b0052036c7bf88d888c31a8423089070dee237444b490791ba0cbc44b48fd865e235a46ec47508ee1a3c27548d78df2118623086119fda2812230c6b708c2494448388fd0c22235c014801b01b216ec4ca922f1369235e46e88d70b722652308d20f0046185c30892e70db923f6907846124a223f43c49341136123f648388fc934302c46ed49958f121a42483c907123f27a428689d8920f118473e920e8f7b0f6c3de49019cda420247ed05508c3008c50884610b763c7428586b70d2226f2230c4610836483c01186170c224e8c36e4461a41e1b9c47e901d1e3a483c370850b0d6e21fc2dd86910b76142c01189a114424c1c3e8887508c123f678e920f0dc2142c01186b711fa240443f85bb0d2216245104901920e247c2dc869091fb483c370887f120226542c488fc920316ec78e850b0046185c30886dd12022f3c3ec887b0bce1624709490185be240278ec0231e3a26f43c48a109e3b483c37385f29e373c6c7908f1c81170a840454feb81f23faa928c02314213c862598f20a49b030c0a052358856) (ReplayFast.packedGroup 6 0xc5408082c901b600840719259140226e44ab89a7141a10a42dd892d8f123b62472c3b912d90086164810b0042009c81181031e490e260858ebd0592408c0858ebd220e0e2479242c98422083421286b105910c56085831511ca0cbc02d4315925a24dc18a805a926f10fc1878936925b24b449c892d12fa042c88380e71d7a3c9406489ee8fc303243f049b188263ad24d4c3030fc126462178990934b105c2d849918f124ef24bfc42f085625fa4c5c15f1e6126067a484c91e9d25e64d1843112d504062538100925b077c49647e192e2039c3f04975882617040f442f3889a0bca172c74105c925a61e48ea692c320d441b88270fa20a6c5e448c78bb24f1a1bac019004e035c4688ffb128907c602d837507d6231ca28868b03e240aa1bac01900560834013837502e6400c8158fc7210a0a7c06f8f5886eb0f84211837488933fa47a882a385461122490c4290856248447c896888933d041508f4485cb083c109844905c924ee17f8456924b25cc94893b29247173c2dd8459240a20d441d80c3215e20cc0fb85e701c6142c0a04921885a10a4492490f85fe25b2179c6cd05e524260fb80e3028123e61078211089624ea47ac5cd0ef523ae3d28eda8c331864484890e8c3305840af899083e3271c46688ea80b74d8402d40ff915e209c168877a80b70f9c4b0844100b64e9c49c405b92c210fc21e84430882083c010820d004e18644ce8963135e25fc0f8805b07ca23d407f88ef01ce0c047d28fa71f520e1c7c4835903963e120f8c961088610fc4bf89630506267420a843d135e0ce42208427004200ac0d3891b030223e449080e31cbe07c2490c443087e25fc21e89af1236060401580210882069c1078fd505a63e1a47cc443087a26bc48d81810056008422081a71fad18664918961087e186449f9375087a10fc4b4896711ee060447c87dd257923e621e843f12d20eec19c8415102a057c1b248f58162016a30cc6190fa2258421e897526ea04043e88eb111ea26649838a1491eb1f443b28961084e23d447c8247132123e62db8921136223e24bac9811d624c1c4d4461992c2109c2ea87dd03ee10fc22186190c26083c36e88d692e3173c762495b8fae16f2491c70d0032009c4b083f70ede037c2da802b1d6205ec21f843d0886110421388f5124626744d7897f13e6287420a8339050616f406781670f9e38144134923805600640bd895b124626044c380cf17921f3c857937522b223e24b7c3392421256e20a876512b625e44d489eb050625ba4adc4150eca08344ad8969134a0a0c2de80cf02ce1f3c9a88f2c92b710543b2820d067224844b8930702ce033c3e78f2d265a3cba490c339082a1d9414188270f9e4c1a47ac961087a110c2208963128624844a2895b260e1f3c857915926ea23d24b0c2110426107c8b8840a927703e4178405b841e083402d49378422084c20e938726fe102a496c441083e435a484c16711f1239620e8019042208340138329238923361828960857b0fac15e48cb87d6231e05888ca912b391495e461d8e66437a305c429085625a2014c517005116ae3998e288ac710b4217893a879f0f54752410193160064015810102e60f3c2b1890f02be16ac1e7890f02be184c3058019004217c428c849313b644747dd84b11f7916ae75e88e51e5603244f54563921215fc49b43cf8b8a182c00c871f0ab20f3c2ad85a7091e145c2f443cf8c32182c3b3887f084a1ad2080c61d079e26e4496842d1316103c2e28f77112a18741eb893700424d3430985ed21fa17242d582110426009c81785650ac63f640fa9035215e0ea441a88cd0816115c080842505fa4fc446349378b8a4d344fd461d8b8a4d347bb938d07d61872496c5c51eee24b2479c17f257922561db8895119a17141088213269a4e342f685ab0816109430e80db11bd18763098019004200ac30e81b10e9e075c3b4817a919b006401585f10a3220840bd82bc912b0edc2e28019004200ac1fb87670ee205ec9bc85f103ae07740d883a90ec21ba427480b126e515b60ce855e89531c7c85a44038f3623321d7c41721d10eb62ee90ac86eb00640158213041a0ddc1ba872702e90dc61898e3081b7084c10683d506e21c3406d842306ed036e4c5837107aa408c0858019041a009c06d8f4106b63d1a1c4c92d01ce25d21b8c3d50216083c1068371087a11141c4827504f61a2c19a43898712408c1ea8f550216184c10780190042009c05c83ad0766075c2af8751217e12a406d8f431e8e3d2c79d8f4f1e92132443c43ad8712042c00c8021017206cc1c0902307aa0dc4223844507ee184c109820d039606741ba84a9075a0ebc7a38f2b1e963d041ac8b28875f006401380da875b042c883820f041a401c7f88f8f075a3ed21c4c10b06e210f422283d50702111c3479451066a382405b84ad220e083c1068389200e3fc48078f8f220219ec7da8883075e408426d889f20150e260858371087a11141ea8381088e1a3c70484ad220e0e2426d8403234a411a201c64f0cf6220c36d9195244601a47ca43898702408c1ea8371087a111c222810b0d1e514419a91971c1202dc25691070032009c1c4864f0cf6220c36d922300d2036c7924389803200ac106838120663ff47cc903d1f8201a420187f5071208dc82b80e70e8e23cc49b43af895a)) (q (ReplayFast.packedGroup 6 0x220c89586db2562412c26d80b904da40d47c992a9039d028e08d8f5701a240a409580bf1be2416431480e31d1600dc2698e271ec2221444182cd22561b6c1028221054a0a7440580a3209601fc8c0411b81c60344745812f1e16018c269811b11923eaa097c64f0c5203448148073025e087482584b9092202dc136903510f24a2c7f28fc502961fca248c04d01a240a405c826d206a193c43c928b039d0a860e58fc4843b01340689029025e01cc327862909b602e41369035099e4a2c01881cf9f8a072c7f240d1843a412c2488f0b01a241041af905705423e7c2fb905d05aa073c0858129101e3d5a0e7c0d120821244785821d20960a847cf85f720ba1314829835f20ae013426781ce85431244785821d20960344820835f20ae131482984db05a6471c50581170fee3d5c40890cb060e0a8482c44c589223c2c10e904b01a241041af90570c9e18a4262888d1f3d13162488f0b043a412c068904106be013426d807905fa085411a813120ce09da068c4911e1603447cf84c520a604c42b544c581a23e7c2488f0b043a412c262905d261a12b427087b720ae3d5c3279284898b03447cf84911e1608748258655098a1edc7ab804702524a1482b84e11d69131610e904b09223c2c03c84ad098a449482b456b81a23e7c02284911e16087482592b9138e415c82e856b040a44ac44284c9242915ae14a829f25263d5a068c4911e160874825807901a2414c70a91fb20ad03462488f0b01a23d5c034821d2096271c09b905d23721fd4895805d052a0372068c0690c661244785821d20960a7c994810f01761f9c06886db09fa46e48298495938e4172248c4912082132c2b5905709224104319803700c6087482584951f3e4ae4829811f1d4a49046f5905d09f60a548ff9058892b044c24a456b89224104319803700c60874825864f099a286c2b5889b1e324164166905d1cd6414a248c03700c60874825849120ae18a432786d92372471c82e8f9f261a12b426b8f1920a51b6601b87f50db644ac75e92f31c3a12b432ecf570caf432c82c4491806e018c10e904b09b2124432b8f9f05a625343d587a922561b6c70e823920b217d486592af1ead195e10e904b25724c348298ea520b91246268849120a5125616984951c3a017482c82950ad6195c82b456b8c9e13342b584068caf47fc82e84cb1d3112563f783b509962532248c21d20964ae47cf84dd0cc20bf41af8639259e3bbc7ab813d053e125482e91270dca004c29384a32752124224ac0690cad087610e8495097e3c2a24ac21d092a12c4820449594b63a9a10ecea700e20bf410a865d1e16087482984e9092a41043d092cf20b20b147ab82a3043e1f9c36d91b920ba1b9462044959d4e197478584951d5e212c13990348cbb3a9c32d8071006e197482986d91eae00f408c8f3f0c5a3a641669059139e417232ec0371d4e196c03887fb023e417473e865d0f561ea489586db1c3a08e482c82cd23c91b6601b8ea7259e410431986d90f521f9c4a690111f3e0a5474946d98cb601c436d91b9047237bc82e82cd1f3e1b9436c812d017e041493e807b23953a9e03890570c523ca47658f0b006e3c6401e8ea720a53b2e82b8f29043a414c76592f324b61f9a794c4bd20ad3b2e82b84bd1d4f3d5c32d80711d4e3c2c01b8ebd0db60f0c2038f9f059a04b405f810300f63f947bd91c1012d3af631488830ced3a9e314925511571b6c95891c71f3d087632d88ab1f3e087482b86291c322abc44192b11ead08764558f9f1d4e3d5c02392b102521f9c968904109ce432c82c82730c5a38741509035008208747e2835b217e417a753c7b714b64102425cea70cb601c477e87f51096488c79491609d6b481c7578075017209cc0e58ea720693abe82582731fca21e481a4ea7a52e3f120e7c07905fa085411a835f09b6415c05c8629113609dc0e7806d1fc93a9608f8e999cfa455ca0f4e93825a0372722c649041e047c26992db0cee01844458fe5076a48ec04c81c31f8938c61318251057e40a480a91ab239e3e7a709c62704da098c12b90352002405401892971cba3f94704cfc51dfa2212702c1c3037a3f1491d8fe49abb40d4814906308d211546ae4b298b8e1c7c43f86ad0d4e1dbc3ac83f90cfe45ac30f47238d0e1c8a50ec75d000a1d8a50ac31321a9283600b8013035928067d8871f225927ee2098835106e42bc3e8909d037207a24ecc445080a0d2406c49d393a627624f9c41b20dd27be03192128b2319242c847f18b9e1fc22b6c3d70ad912a62e384a88343177c0d049eb88463dd244fc4b9113d276e2008e92938f137c8a349c3883248e2155c415055507b620c81ec90bf38cc42f4839881e20e201ec03d263d236e1f188da934f0f5c76547498bba1d243c1497d88860be24abc5350aad0e2650384250711254e226840a928f25cc16b93b281a300f4068901091af235c8028f9d05aa3e3a49cc5c12409237e2168e991c85008601088de926f0ee419c8eae87131ac49c340218042281a18ac413085a173c2ae845b022242ca010c3150202042c00c820d004e008416480d70712408c89e82fd042224dc18289b8926f254c4a389630b821444772878905e717341594211841e084417943898216006401380d71386257c1b8c305018e44f2164c42506e100860858ebd0712) (q (ReplayFast.packedGroup 6 0x86a029cfc500823c2c035905709aa01940299035243e3c9a029c06b20ae3f140208f0b006a40a4029809184c24002029c1c309010106020900100a600d4814806b20ae3f1412b826d202a4a3481a4059a36e4052029c035205201ac82b8fc5097a133c82590530f42271c82c905d04da40d46fb8f92808300d41319028806b01ac82b80532096193401a8561097a125c428929a806b014c8258035008240040488f9f00d6415c25e805904ce094481a901510f203b208bd163202903b633d8fe5110602d412880b7249e405202cc041022d014e01a80412002136c43e4035808240040488f9f00d63f14785803500a6087c8258059095a21f202cd0151e16415c15280ed00b2199c82e42a59e16405403182a520ad087e10f8f0a854b414c08f92ec843f01ac82b84c100d6415c7e28053043740546fe83b51116226202cc64f00c6016416a889b1e7e188c7ab9059057e43fa076c4d706fd014e03590570082400402983b5111650dc43e405380d6415c02090011f8a014c8298ec110fa412c25680652435014e269811f013207041279034808302447cf806b20ae3f1402080d10c52405410d8f0b06b2416431e821f110a44ac979820501da3d5c14a905f00a639a487f91a720a6391482e421f9e16415c152821f20950a96068901520ae085417e866f054a0b4c337807d041e4c6c177869504fe0e6c87e87490db90d6678580d1202a415c020821505fa38743f7912b076a221410f904b0cde0a949898f1d0c923f9482e945d26350a96256837e843f1304510421b81a2405482b821b2256221410f82a52095087e03e929c84374bcc10292831ead0246035905701224004314821b043e3c2c26d84e52096414c44f91bb1c31087e10d84ad01224004068901500d6415c7e2804100be253498b821f0f560ed47ab90592256222c73480ed20be469c169d05d0c924c4a10dc0912002034480a8fc50082086c82c8e1d225622140359057043a0a96314864d0ce9087e0359057012240047e280411c3a1fbc1da84d51299086e048900101a2405403590571f8a010410d82d720ba19a416682fd0c7a432c7ab810f25e61fbc1da848f002601348848f0b04fe381c1ce8fe48437034480a8a0b1eae086c10ed1b72095086e326862921964164a018e1c8123038c03590571f8a1914048803b006a3d5c7858251202a0b4c8e387f90db62144441821b2096227c82984e523e102460488f0b04a2024478580e300d6415c80a82d3238e1fe436d88511106086c825889f20a6139443e421b80d6415c80a864f0c8a0bf47448f7f00f2136c333905d05ea099c10d86750b22189482c854b20bd086e81a90151f8a3f941d981b7070e075c58140918c8a016403590571f8a044c04881c1206a093c80a91c70ff20ed46f284ad091d024643e84ad012202be82584d71e42414a048c87d095a4c943d4902122ce4054089808901c60bf4a1892b5113e416482e905328c21a5433486e1057e1b4c09e8a7f0a4901ae7e280af1f3e0244814806b20960d7c7858035258e405406890012272020c7f28df904d240d2035c09120523f140359053259e138c7ab821b202a21f410e90008437138c068811790fa4002035c091205201ac12f901501a209ac800406b9f8a024481480af1f3e01ac08b821b1e1600d425d8489202a02bc048850b028a3c2c81484911f89086e25684e71e1600d424481c3202a024c3d587a92256408424c85f504ba094c81a92ab2001046e25d8f70812302441388f0a812302bc7cf8fc50112017c01a81c304de099412c903503ba40041ac809120a644d4268809302361eac825912b09b2088451d862d0cae04fa048d0151f3e017c9678f5701221eac3d4912b0db6086c110821f052a17d482c823928c2236208dc05f01261ea4810916304b24052057cfc5023601ec039807f00fa3f94785904b202a00d4057411ba272046c825412f84ca40a208dc11b200209ac7858253202a3f140e18035097e477a08dcfc50236405412c9029025e414c96792b91eae412c10ec29f0082097c785811900ca097481a81c710b904be7e2811b202a04bc12c9029054a0874248c089023e13440e18a3b04ba0772152cfc5025e09648148041095a139c26c8f0b2096047c0e1806528ee027c82e90590dbe097484d8a42825f142c12c90290cc6083c020810b025e12b427384d91e16051c82581c300ca51dc04f8e2d20ba416482f86950b2e39a2097c259205204bc10ec25f1e1504be085850b0082022426881c3028e026486587ab20b244ac70e411b81a240a41388f0b025e412c26c88a92572414c137903509a2046a097c0d12052010431c812b20a604cc96784e31eae04bc82c821f0fce1b6c6f082cd02060054247412f89c604cc89b412b81a240a41388f0b025e12ec085812b1cfa51dc7ab87ab20ba44ac17689cf043e4162097c0d12052028c82b82711e161344051905701a240a41388f0b04de40d40e3803700c6025c3d587a922564084360905f025e3f1485f84d9039f458c825412f8146415c068902904de40d41388f0b006e018c0e380970f5e44a43d5912b06b237ec11082950bea18b44539059059a1bac44e411b81a240a41388f0b006e018c0e380970f5240842b091612272412a051c11b1eae028c78584cf00e60344814812b00a6193c3148677110a) (ReplayFast.packedGroup 6 0x1ecc712406b8066045a020c2cd0066405413289cf238640a201ec033202a018c00d9041007218cc01b86d51f8a00f43d587a921e244ac810805d04421b0414a834f06ae0104829806b2572073a035d05f0c6e0a5400d90411bc60b6481086db0066405406890290c66081c2368e8b1f3e01849eb905910460a743518f5702724b14893904b0cb637848b090bb05b614b441886fe80c3405482e88d92581010600d904100664054068902900c600e44208fad1eae416402791ff0576417495f8f9e807b00cc80a801b208200dc01c8e24806f006c26590408067006c820825f1e16132c0308fc50036410412990010c66097c785803904ba40d412c9029041e00cc8258065007a3d5c03587ab2256387402e803720b20a5402091ff28ee4172035c01b208200e44a68f79043900de00d904104a6400431982592052097c78580332096019401e8f570072387402e9059052a47fc749905d0f0e3e7a019c01b2082097c785803904ba40d412c902904a6400403587ab0f5a44ac4088e1d00ba416414a91ff20c6417422a803709ba00cc6ae403784b240a41299001003641049948f5700c23f1412f8f0b008200dc16b830880d701847e2801b2082097c785803904ba40d412c902904a64004107894d1ef23e7c7f292b92476414c3db8f5680c3006c820825f1e1600e412e903504b240a41299001038211f43f783b5264a3e7c030904b2572414c02084c70935018625a8f268083414c785811f04b240a201bc01b208200e43199011052a013c7cf80bf01bd00ce00d90410dde1ba4814906520b1006e00d8f0b0066415c01b825f202900de019905700363c2c01ac27104d640a40689000806700dc800801b1e1601042729053095a00cc825864d006a018444190210a76227c7f28f9f014640541078257247640a45578f5680c300dc8008629008212b40199193209500de01a8037043d015e05b8176806f010425680332096193401b8fe5142214ea01bc01b1e1600dc1289014806f006c7858041006a052c0e5803720be189403a84ad00661fcc82540378aa643ca019c01b1e160d7c26d804120ad006e030905700d63f9400d904b010644e200dc03500c2415c01b900104d240d4744805700d63f9412990150296071c10684bf01223e7c03d923b00363d5c0608033001243943d485610db646541c081b103f215449784091806e4004030905704a6405425f8269206a071c09783c302264c743fc406b80c2415c01b900104d240d4035904b0616094c80a406b806a018482b8057259900de01b803500c2415c31c8057259a123c82584e320a601ac80a865b023604ac7cf406b806a018482b8057259a412c1e2905f00d6097481a406b8c6200dc711835b2601018601a8041095a024480a8061209619341e2905f00d640042408871038e06f444190351fca4084040839d28ce44fa035c04101224054030904b0c9a12b4035824f25e2020481a853d10ce3f92048c09100c601042568089006a027c8008e7d015e135c82583c520be49d443840afa0a6028c89a409f813e01042568261205227bc7ab820d006a027c1b584ed20b2188c02084ad04c240a43f68f9f24763f9471388832042193c702853b015d027e02084ad006a40d404f88bf20524004106809104763d5c15b93eb20be18940188fe52476092c09c80dc849712b4044913525b102463278041095a024401a423b806612b4712409f8476027c030c08500c108ee17e8673011209f210ecfe524763e7a04fd035043a01ac03e809e843b0bf4339890c80d701ac814806120960194326820f008212b401a824f206a08747ab80330232024404a421f878a417a10ed04b0c9a0104256821d1fca219c29e92f0843b00d491d809f9f3e044c825864d008212b401a81c7013202461da83c51116443482f406b80c2412c10f81c7090209348004061841e0104256803509ae414c030905d0c9201ac814824d200200dc989888b076a3df47cf8255206a071c7bc80091fca48ec7ab406b8082135c82980610cde12b417e8f21041e00d402b81c7037a40d47f2814b15660e74017824b22123aac85340618082135c829866f095a00d4030903504aa40a479081bd1fca2acc1ce840904964c6c85b40618082135c82984ad006a071c7909029049a0bac80090f9006e0e04993905f1cc241647108e2b1ead014e1289000808301041db8673006a42fc3af4041806a42fc82f8625206a0104800820d25be14f41308267049e40a4785901509aa018c984889b11062224445905d0db644841da91c713de3e7c7ab930d247638142a2858e808340d4029901504b63c2c01b82552052010401a806b1fca01840de9317013e1972035c14b15660734040839d035a177c3c9854d236e15ba029d035008200d485f905f0c4a3a2c32780d1205209b4785803700c64c2411d88851106222c89586db076a08141108239012e0d541ae8431050606f4940404180824054068902904da1354785404184b63c2c260821c806b00d48148053206a02440359057006a40a402990350436010478584d51f8a18a4152921920290a9601a902900a6087e12a90348437193c076c2552029014e029904b00d6415c0208f0b09aa00d48148fc501da400445f928b22024054324838120ba0bac87c40ed80d6415c0208f0b09aa00d48148fc5049a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260129029003641040008f0b0066415c00486470c9e192410d901520ba40d41758085038e43e487e93e91bce3e7c02f92eb0f1d002600d90410066415c313922b0066415c00d904100023c2c01c8f3920be009481480371f3e04cc03f803f00823d5c00481b3038e06f40e190351fca3f141b68255202a101c1668103002a4662020c02520520004785803320ae0ba48f18f5d202900fe00d90410066518c82b40378066415c00d904100023c2c01c8f3920be189c01b8f1f0a7a461c0008f0b0066415c00d904100be386c7e2921d0f1e3d5c0d981c7037a013c81a82cb1fc900de01990570036438c82040258002006c01a803309ea0004785801b208200e401b888b076a25347cf888521e244ac012882320ca3d5c800812d00a245ba012c025202a0004785801b208200e401b888b076a25347cf807d0066415c44290f11106408410780350c4e4164020851b0dc241743248df32096010c7e2803f02323d5c8b4923b09390106012901500023c2c00d9041007200dc44583b5129a3e7c03e803320ae2214878820f0c4e010c7e2803f021604642928f57017e45a402788ad020500fe01b8885003641040008f0b0072222c1da894d1f3e44ac0129015041e02649178e05206a3d5c1279329200100de019867b20ad009600d90410066415c313930900023c2c00d90410066415c0689001041a018c441888b0db60ed48e3878f13de3e7c7028f56800300cc82b801b2082009480a8e5d006a000482984df209600cc82b8025202a193c01b9029003641044418059115600fc7ab40018002416401b9029004a405406890010066415c327801b208217fc70a8f571f3e0afc8d540018066415c01290150c9e00dc81480350036410431386770fda22144418f9f21e201cc4118f57256204a405f904b09be414c7cd800123d6021a012c037205200d4019905700364104012864d2096137c829804120b213ec0458052808300cc82b80250c92417400d90410cf622148788251200201142bb905f0e2612ba012c01b208200cc82b80410c4e19dc02c90530bfe3d5c44290f1225600d479c804320be3f1404f9001016e017414a804702f202d401240598036410401990570c4e221487884850a7a220c810803509be412c79c80430a76417c7e28fe503963bf40a590f32001010600d9041008a014a01bc03320ae006c7099040806b0104034904b00b2006c82080351e1600e401990570c4e221444590f1076a01ac7ab806120a63e6c7be90591f3e4c3482e8649006e40a478c8e45202900de00d90410066415c31380371df20aec3c79001009e058c7e2406180d63d5c03690290272148c01a8f0b00d2412c0199057003641040358f5700da40a444583b500b200dc3c7806f11061b6c37391b700c101be1bf86131c0901b644583b511061b6c034904b0036410401a8f0b007200cc82b894d1f3e4c341bf905d0cde3d6c80a406b8066415c00d9041006a3c2c01c888521e2222c1da88830db601a482588231a4a487482c90531f3e4c341bf905d0cde40540318f5b012a40a4085913680d3006c82080351e1600cc1cf905680b300cc3b040418036410401990570c4e464c33c80412095012e8db827c808300cc82b864f00b100de03180ec806b00cc82b80372096193401a901500364104128825b200240d40208c0d25163822020cfe500de00f6019905700363844820403780b200d601a900100364104019905704c640a401b91f71f3d00de01b90590066415c00d90410c4e00d48008263205200f482591ef20ba010482986e10f75010601990570c9e006c82086271c32220c2ff88ab1ead00f601a900104c640a4020803d1f3d010600d90410066415c3138e1500d2414c44d8494807b01e401a9001006e41641319029009600cc82b864f00364104313930d20ba226c90a806d110a220c7f290f10db638c47ab85ff20a604c402182a1017100de01a9001041a00cc82b864f003641043138677110a220c87886db10463d5c1318267205240d48e391f31f3e3f9491d883f1f8900d60199057006a221401b4035806a412c068902900364104022803320ae43c48958205052a00f444186db008201ac82c810d00e2414c6928f57026a0372038c235138e0dfc7cf806900c101ae020803320ae006c8208627008a44ac110820521e20b6442280d12052193c103808908da3e6c35284ff0c5e414c297833d0dfe04ec3e1812715690106019905700364104022912b040a0a54878884501a240a402080d1205200cc82b864f0036410431386e30dda4174829879105ba3d5c9428f9e808300cc82b801b208241647cd84ff20a63d5c09d80dc807b00cc82b8037803619f482040358036410401990570c4200cc82b8071244100ce01b8f0b006600d480a4037806e40d401e8269200100f60199015006e40d4068826f205100de01990150036410401c8037007a1fe41da8e24807b00cc80a801b208200e401e807b108d00f601e900100664054031801b208200e4035904b01223f9404191271852414c82f809f0bea18ac11c804120b1027e00d90410906010c27d84fd1f8a41641b98f56812301ac825803d200200cc80a80630036410401c8387255217e411b865509060b3482e89cf20b213ec8298265257240a46fc8f9e80d700cc80a801b208200e4035885300f7) (ReplayFast.packedGroup 6 0x8742dd847308e21d942e6859c843708e4758821d0b76086c50c89ed1bd2257488789931c022694488934311cd086e16c93070436267c32c89f51bd225943588a2c84374c1c10e85bb08da11cc23887650b9a20b442a821b1336196435089f10bca140210dc21d0b7611c423985cd0eca20b442a930704723ac423685e508061624175821b0a021a8432c88fb2686233a175c905090a262211cc2d9047208742dd847308e227343b285cd05de20b43e782eb0596171c78889b31bd22522175c21d0b7611c4239882d0f9e0bac10e85bb10ca12a44c1815927dd0bae10e89bf05d64c1c242898288c70c6c9ba42d994120b6411c897d015e118c4df42d9847208744dd8eb105b10f0e87e810700fe15a21d9c9ad0af626aa1d3c7412462169c1a4919d0a9e1b24362805f0246009a1a4c34928e908e610e87890b760ecc11c83a708fa28b448e8485133e4c1c2c387d313c6218c1e14485868a196439083e300be120e3a1875c88fb08e410e8789074e2824231c73f043a16ec203898d260e161c3e989d710c61a24739834e847308e4204c2d90439101e8a1865908461c842d0859f0d5a1a9c7fb806d07fe1c2c3bf86c900bd100e10e82dd0806284c4c9858107c61c8419f89dc880708742bd8587132e277c1f192d687870d3c386917685b70b6c10e4239843a1e242dd846d08e20ed451685c710fe3c4435089f512ca033c11c8de8876b02bc50443b3870e0e9c1d983b5043a16ec2368471145a171c43f88651e221a844cf89f512ca2f3c067823984721f521dac21d015e160c51143b3870e27da1d3c39d05f20fdc3b389f6873b287c516839b90fe02ec35686a707131d0c39c8026870f162410e437d8522021a1bac2ff11c90dce08691dc86db10a4472436b856e42da1afc4130312174c4ac435d8f0a118c1fb80710b660d6e34b877086b31b1477b43578d661dca1aac1970759083e215820e869f11b423981670a910c2e03d90b685bb0c2c2c482dc861724442c18a12861324c42c3892a85df1e244e442eb937e162447f42e988da11cc2db854885cb0b942c48583143e25f450942e5923a24444be82dd8af6244a16dca250af6287a16cc9fd0af627da16ac8e90af6239a169c9350af624c2165c9c10af626fa15fc6c91f150aee1f48460856f03d4078802083f7112c03d81fa854b0c1402942a181ea4f7214fc3f70ecd04e61e68138853b1e2422c4221820e413210eca03043a283c9c08220843b0a9414f85d10eca0a84110829d043a11b4239847114ee1a842be934b13a10a962df829c8543142c2f8429fa6f227f214ec2211d6227da110c2211375086e236847308e2032410d426f8e2601a2110c22113cd09b62b388e284d31c7c73742678946447c3018013091d0886504821d2706275c11088e084c3170c2f485a70e3e21fca0d93370ab109768cf85710e860dfa110c50f0441096620983bf0e063802128c747124d093e137826d09e9092e35086f084770d048ae423990ae141a11bc5db0b8a17ba110c46d08e23b942e08fc2843f1cbc05d421da32e282210dc82f0a05084e23984710b3a1f940fa4211a57a07d421689cc841f0c0c1b1420d81660752103c3b703b9044623984710b3a1f943ec81f7022207aa102c0b303b107e620d915e83e3108c39090c8839f32c40738be4838301ec101417d885e1d941418411080505e60bc9089096a42420bcc4cd0982420a0b1d0af115e251a09cc341211504d6080812fa1de2692096c31300d23b5a095ce01236238a2094c47108e620aa08fc4452789046e2e28772823330243c48bfa822f013c6618174822717342e78bea82070c0c28441018b72185a076c4111321036e2e088a081a303440af81671695034658c816119c500ce31d8697004d006600c80328177006459440af80322802051c0190e91027e00c923a813300648a640958032483a048c019242d022e00c9094810f0064846408580323b3203ec0191ca501ee00c8eaa80e700642c940718032409a037c01910bd01b600c83a680d700648284069803238ba032c0191c75018e00c8e3680c3006481f405f80321caa02ec0190e35016e00c901c805f00642cb402b803205f2013c0190c3d0086017801980ba00641c4805a8033017400c838903e1006650389b900be008408080190056084c1068027084621940ba837c804f01741c48019005605cc0138619210a01840af89150f12246c43f82110d42240c02288f680c301744cc8789133a21fc10886a1130e01144b3402780ba0e24209820f041a3edc7248fb31f6a009c795829f12be250c3c4909f12c61f3c1728211128a24fc19c9122804f01741c48019004e037a010c05d1196008202fc05f00ba016c030806500c610a42178921135e0dd446882111199018e02e805b00ca268c21984351252018c4e540658c1625e2030c05d00b6036c172806080c74114010406180ba0184217856312fe23e4477406180ba234c4e5843b087224a447c896a80bf0e2402ec0210662281a02cc79d21624262029c40f11bd01160678ebf1bd1010e2e78eb28083031c7ac403f889632f201ec4d51ec100de37c86950df500d61178e96806703f407d802f211a2002012c68b0632006e787827c8013019c05d8798800300cc82b801b20821324019801b000200d427a80011e16002482580650079)) (q (ReplayFast.packedGroup 6 0x1ac482a84130a42264434482fd0de511f606e84031eb10f0623e8d7c8433085c10c83c089333e8c07084990f2d128e1da855d06c62f5a24ecfa3012237b403e873d280d126e0c58011a342004224cc73700f9125e1e692a4892b1acc355802689230f543908e3888fb1e246ef406b92ee1b34226868b1c961e0439b806a85b31a2c1f590c70ec60b643b042d38cda1d3a11fc2d308f9028611f80a11bb512266bf830319810fb61f68d6a88fb300c1818c3088f7105c0f544738a221f82238c0750361107620e88dc88df04141c78f2488db44c42fd4329885e0ca21a7c42b069d0f0e18e9374861f0c3c80b43c187820f0a230c5cf17c110261928828871f0e3c5f044038192031c62443fd8d161d6a1f6c30518a50f1e21784291a9d0026217842d17e1001e00380088023001c00843c3800e18021e0c0070f3d0ed6216842b1735028e20e80a28767057c0b08d02873b023c5f6438f81ce32b21c3c4eb0cd6395a1aec9911b950d3e2148c7e865310ac6604315860610ac1418e3511010bae18280ec85d310bc76c42e58a22369216dcecf23a643dc1a5424b8d6e092a16cc8070cda08f43a742d5940a0c54087811d253d0b4e18292ac8597110c9d642b197160c045cd42518b8a3dda110c6a1008908763ee87df0f36207c72d421b8d16129c11e83d504ee201c01292610d5a08ca109c6a106ee08541584211944e1e720d6c151010302040d641f38cca477432c4129820a3e8208ac43b0eca42bc457838f104d04462e0843b127221b49c740a386524dba007c66b0785001e1288a0f076a27dc1c3890b000e425c1da800f043a044408a80a3059504561d9821c8147104c1da80a30436087498283b9022a15ec4c98407143104564cb8407144504468b680068147001c05191850811028e41b87d105d1024e111939e800f001c497400f800e024c007821d12fa3ac41694093801e110c2f081ff043611bc11083c0801f094400780070ca624f2007ceb1001d002e0588140800f084400385310b8e002c2ee80a327ee024c3b78719022239043a5835c8223025404c856e8127177404940a38bba14c42e3876b0ee21ca4049c3f707fa028c34d878480170944003853d073a0842003c21b08de413410d846d208608742e7821b0b760b6409488750bce142c23884730b3a1f9410882db09b6002c00383ed0826105c10981f7137605fc0718f0d022a003c16a81db028a0f6c1938c0e801f0944172821c800f0b6c26d821d0b9e086c2dd82d9025221d42f3850b08e211cc2ce87d9107a1f940f581e90186001c216811105d5001e10e85bb0b9e11c423982d90b3a1f640f580c303d20b6c26d84ad043604a443a85e70a161f941088561000e08742e7821b0b760b6409488750bce084473282d4800f042c003400b85b6136c256821d0b9e086c2dd82d9025221d42f3850b08e211cc2ce87d9107a1f94108856108324f6c5e481e901860bac16a8007827e08742e7821b001e002c00380e303ee07cc786843303721f1c04942d585aa25f446a42eb82b208742e7821b085a116484e82eb03ee0edc0e2817f05fa038c0ec814111850b6e10e85bb0b9e11c423982d90b3a1f6416e82db1bd208744e8858713d90bae10d932e85bb1094245913b0c821db216dc21d12ba161c4a742d584a2283a108c21b1d1e0d3c175821d04220b742e7821b0b7611cc238859d02521f9441e88750bce0b6c216909d08b204440bf83b705aa0c2605881d885b7087410882db06120b721a7c21d04220b6c1a782dc85d7087410882db05ba0bac1a7c413061311ec16542eb82b208742e7821b0b7611cc23881e90f9e3a3c41642db84a20b6a108c21d0b9e094410d85bb08e611c475882d90b3a04a43f2883d0fb221d42f382e9139a28941088413085a420422c909f0b0205fc088891d076e05644f1820511e10ba638f85c7043a16ec3b3887f07ee10340f481590ab6156431e85a70f061e1434a806c85b3086c7474251843611cc238821d27da22cc2e682eb0fb216ec128815903d20fb43bc872f27de100c16c834f07d21d9441688610eba1c3439082e91325094620182d9069e0fa410e847308e24fb43ee865304a22254184425185b20d3c329825107d241f41e34251880611cc238821d27da22cc10d85cd0e5e238c3bc82d3086a09421e3c2d908060d3c1f4821d08e611c410d82eb0fb24fb443a875d08c21c841e3810111d90f1e4c4930713d90d3e485821d0b76162417587d91c020b641a7843b086a100c49882dd132626ac0d28747078d100e75882d8869f279c10d847308e208749f685bb0b1a162417587d91c020b6443a810114120d3c75889dc869f0b642398471043a4fb4459821b0b9a1dec35b87790e5e16ec43a85e70a16118434483dd0df20ccc46742d985b226ec10e85cd043616ec239847127da21d42f3850b05d61f6441b88b3082610bc3f48459213e116c3bd872f076e071417e86b7122e0bbe3ae87610dee1c4c33f805e85b30b6410e85cd043616ec239847127da21d42f382eb0fb220dc4dd8413085e4e3c22d811d11c10b6610e85cd043616ec239847127da21d42f3850b05d61f644dd938f01864f4c5044239864e4dd210dc2391d620b6410d87d905d61f4c431821d145a0b6c177899f090a0b92177ca1f043a16ec1a7858705ca1c34a0789e285d7) (ReplayFast.packedGroup 6 0x3c5c09687130bee17e465983031b5611cc5f345f9806a036c7d18f170e2617dc78885a10e1a443c2a9878927ea34046e28ebb1a8117de15f8359004d17d634489a681b72b1c6b780350f1237442f185250a0e46149e681cf01b513062f18e62806b130488780348b1f163c7d04035958e178c01a85491cc517a62ef8197038106ee2e381ba8b1f163c5e045b187fe37fa2cec7210a9b0de496988248a971c94342876289cf0c94916449f885210ac53940358982443c01a8ac688f3125432c42eda46e1fa216ac66b0cbe13ca01ac03510ca1302046c3450a624adc2c88495093e11e201ac4c1221e023401a85bb05aa4f345ed85bb05aa104c2d887d110ea185c5f3408d8982443c01a85bb05aa104c260854b011a0d6c22d842f08522e840f88b90811b00d42dd88370fa23b942ce407b885e10ac6594035806a443c26040358bd200d42098dd109ce21d47268da8806b130411d842103be112c1458e7f24b202342a68ec301fa03ec176807d263600d403d90a9235218d413c45f3885210ac63d45efa3d2370a2f4c413098208ec2f494010bde21d443d87d1107a3b9422d8303194d17be260823b0bd250042dd85ef06c6139c6d545ef8606329c30b8cc68bd3178c92c85070a4a474487b916f212e3d340ba80c91f7e368c0b08b5289ef40b43af44c189822a9426084f70aa62b1a27bc4c10b762a2c560840f260e1f3c3e888af106e21d42708a990e9a1d1c56485cd085e23f42f3877b08b60edc28586b705fa0bbc56344c1898213dc2f48bc10b9e16ec2f787d110ea100c2f345ef934a357a2f4c4c109ee46146b885c9826a357a27bc4c119ad0d6e181923480e30d6c03844c189ee144426085bb0b3b0b545e944c18b3a461426084d1085e14442838da3025a059c64f8303136116762888cec89ef167427b85bb05aa17243e88ee517a5172641b887509c2179c5da85cd0e9a2f9a27bc59d09ee13042dd85c90b9a04d42f388750fa24c1c6d145c9a30a371498387d1106e13846a08747034a47e4296849f012116762dd82d51752172443a859c8b931f447728cec8b3b179c2e68597a30a340227bc4f70b222ac42c38ac08b2716ec16a45918a62171c212871f09524ce43ca458f81ce322a2bbc5cd116d15ae34589a68ac735649838cd284bb065c2ef825c807f0a2c01f45538d6221fa2a8c17707223f1a271c51105c91306260819709c5130629884c109c7109427144c18e3e171c73744b38982154425990868aa3411c2668f02898340e481e84c11e010d5e212871d06ad0e461c88a4102be2a322a6c28b12a513de2f184f90a424152060c0c109ed152e1818b9e829b1e0c3c2814d239915262888d648a7f3f4c8db856c8a77102c307834a84770f3411d452f8a16179a296c5a12545144e34f80268a1f10bc92845078a2236a2281c42f0a0310e4a0244fd8b1a16246cd41c188960702271cec909c61e520bcc1791e3513e628985111b0d139e0808da889c71acc35583888207103c08144e1881e354226dc6b114290d1e1a38cbc89b316246d144d38b72357a268c5111b5513162888b52891316246e244038a22357a1f6c51117a50ae61ed92e10e4219649ba82b927490e76366808c871f37242f9800885cb173c3d3897081b704147cb40ad8e5e1ddc17a408f96e616246ea4043847a0f4c5f94009808637249c48ac307da0e741728ac3008637249c480dd1ad600246e5808f1b4a1d949c48c5312da3b943ea87c1076e1f3c9c4840301b60e3c344833f14521d8438e838709263a54056866b09e50e3e2e285e90b92129c2e08261071e1a843b5871d091612242878d8e8913049c7b984f9099620b429f8d96871f363c67d84c51b7d036e77287d510ae1f049c484030b8a142c28b807701b6049c071838f09a21dc41fb83fb06320bda047c2e5008637246b5808f0be10e761288042811f2b0c9c485170a16129c0478db709122d5a047c4031dca17043ea87c1024e0e7421784d3011e2d82269cb4d04b233921cec39d16e5134628586a10a0a132c6c744cf86323daa262c50f26790b9656180431b924e2420180dd118e131417244c7a712171403b86ed0e621dc2262c04327121714070807724050e766db839d1b3d12ee1df815f221512e61de83bf199912d62128766891310bc2538cf1082609640af83bf0b7e115c6d688370e3e1f449c9840303c911be0d682f08087010c6e3412d8d623c5c7d18713025908fe3c48dca8087010c6e48ac31ad61e2424480dd080608fc1728dcb02471b3477b93c70b3e16bc39e87370946017c09142e588de2b0a11fcdc9008635ac3c4823f109a372a11fc0431ad61e246e58ac31ad6122411f82e5080616ec5ce938e8913010c6b587891b923c442cf8489278e372a244cac3096a0b9478885c71e2e0ed41c7910f097236dc9ea8bf10912032491444b98e1a0e9c25c8dad19e23aec69844b985ca032465689a917c101b67d1806c896b3c5c6e5879701c21c0436486c50e3a009a021cd6b1586010c21784b50b76100c25c810110ea1f449c744b99db2312225acd6b096a010e6b58dc91586010c23e44a380da501a1aed0550dda40aa021cac305ca16ec3588fa31e2e104c389812d008601cc244835c8087128c2888bd71946104c02144a389460c0c6518b9b0192281225acdc90b762b0c17286910d6e))) (q (q (ReplayFast.packedGroup 6 0xd601a850d011a2d244e9839b0b123632046c08d09232d4c6d4839b09b102362dc80350a2202343178491064229445638a3f0c3e10b4344805904b22a2a248c0350bca16e4046862f09a601ec31885ef00f62f946e88cb10b72104c1d79287110e1242269c5dd0e7e1e0c1fb87670c62134c30c463b8f1213462688ac8811b023431780350bca461431d8b530b760ebc6768da90c8b1a2402c463b885610bc654408d806a14440468ac7147e18ae1cd8589158102368c285b9006a18bc285808d0f1232cc6e8865d0d1218aa046d18500f616e4318808d0bdf0e6c3448059075e1932046d18500f616e42ef8cb108264a1c1d7865518ae33fc41b808d0fa217ba318cb65161218cc358832b0c5912261de863088bb357c2868d5685cb37a461640598e420d1432c87590e86017a01ac0350c5e1e2417280591626331c1cd85891975016631782e50c8a1d3417c83f70ece4e1402c8b970b9e1174203858918fa18ec638445d8b1232e202cc2f907ee1d9c7c5874d16222c0c585840700b22c02172c0350c8a18bc172878908ba18dc1cd84888c6f1e245b3445d96f236f432d84b510fe088463642e58e9a0b942e782f907ee1d9c22e8637080e16ec2c48d3919f218ee784879c8c6f0be41fb87670c3316246e144fd8b7216dc6d8445d85f20fdc3b3873f0e9a2d942038b5f0b0e2cb458e8b491d761a2473942e588ba0b92269c6890eb21c7433b445d85f20fdc3b3858917bd0b963a68ae715b63e2c17c839b080e0fdc5718ad900b305dc75d81670e1a3efc370876c806b0b9401a80590b76191a172cc8b006b16ec01a41b78826427c0db940a806b134c215803500b2191431d85cf0bce21cc43d90af107a1e740fa864f136a0b940b1845d036e12441cd86750c31124669f8cff0922315a172c4d3085600d432280590c76173c2f3887b107a26d432788750fa20b9431b8649182e13f454946498c9e443c32b8c4e8c6f134c3228059006a18ec2e785e710ea1f4431b463b88562f9c2e685e710ea21ec3e8883d0c9e26d45f2839b0c7647b45d5463ba21e47b45c444d389a600d431d86490c8a01649ec85e710e6058c43a8d6f0cea1f445e78cd68ceb0d7432c464980b235c231dc645178100d602c8645167a00d42dc8b52806b2b842e785e710f620f43278b6515ea10ac01a86b10c91016633d863b00b22c1c3a682f918f20fdc0c08767270a1f6a02cc63b0cf619d433e86790e9a2d4c69685cf00b20bfc622467d8c7619ec3a682f907ee1d9c5ad8d351b6206042db87da8c7719d433d842d0b9e16e42f3887310ea42bc3e881f502fe19f4427863b0e9a0eb48f68c7c8c7719ec2e785b90bce21cc85786750cfa213c43d883d0c9e18ec33c874d183918ee33a867b0b9e16e42f3887b107a193c216867d136a21cc857884f0e9a30942ee863a8cfb2c2433d85cf0b72179c43d883d0cea193c5b2867915e919ee3228b970cea191433d8be50e9a0e6c7c5840705f20fdc82a86e70dc240ac3b682ff0e1a2dfc5c48ebb16f919ee322867917c919d63a686748cf33c5c7d186778e2617da33acd5f0c8a19cc59e85b90bce21cc8578d150f3a2f02339c5cf178119be14186288cc705840af8cd88cbf37a47008c0a8cab10ac22c83bd1a7e08ec67f46458c5e46143228789196618bc3228789230a36ac3178645230a16e43c486550cbb10ac5b38c5905fe011412c86a10cb2340232ac789006a13f625a86550cb60cac358862d09f9196e2c48dd88cab12d45bc8b6f06561ac4316858716a1193e215865a8c8b461431785df0caa327c32285bb1b56197c622464596a610ac2dd864f0c8919568c2862f0cba195401a465d8b72191c32e86328cbf104417f89908cbb16e49438c590b9a179c43a87d1213e47b40ac84a918a1196e17f92688caf4a1c84f91ed02b212a463046558b72461431785df00f6191c32286b10c92193e1d7839b221e19362c48cf88c932d9c20987650b9a26544c885e705a221cc43a887b104e1f4441e909f271e116406183511fba2c72323cb09196617342f388750fa2427c8f68159095232aa322cb65075e18ec321c5cd1ba118ee2f3887519fe1f4404691ed1b8518de84f91ed02b212a46ec4633a50e2bd2318c413260918be59e85ff9ade0e6c2ff462d8a3641aa315c32b0d621bea314c4190672256a313cc2d0602324a30fc61f154918869d88c948c3f29ec30dc2ff14cd155e7078305180d133626692488007000c2ab82c687cb02dc34683e48c3305dc7e34617809a124a1f2c3e504f902a600180a90aaf1a846fa40b98a62155c30b80b88aaf013402485568c2f01d403c937c8b4745e42b84321806a0c842d144eb89d61d8a309c1dd0c1f0f1427844eb89d6183c27944738ec211cc3b1460f809a4f2a0d7c1af1de2071477f460b8b123662300c2231d5a43422fdcb0901ce2b822d1c46907ce00d2239c64307110c86190803481b71444653403588e6036c01a8fa31e2e1c4c2fb8501954a1e24564447381b611cc887812d0bf614046458bc1241a182a280c0db08e617ec2e68f110b461684887812d1f461ac42a98601233e4fd439783890a020a3c34f86b70efa22cc3e8860b9abe269466b4601967a17fe2c48d688bf7036c7d18f170e2617dc2398d708bf30ce40af861a88131a2c1f5840888e7036c01a87891f46) (ReplayFast.packedGroup 6 0xdf49aa42319bd2298209cc7210271088e31582eb0b062b0c1c7847c815b0c5c11e80ad23e9079e111860103ce0dea043c3cd0e4208c49698063010e4b0a323ceb1196919162c1863b85d63722315c2eb268218462c18d6a898321fc05d84918d5a1a9c031433386664cd2179c5cb1b950bae01a849084af2af49ed8c4c80b32bcc1f78a3c806b00d417582570a22016417993cd09821b0455545ff8c76100a02cc25700b2177c01a8feb0cae0dba2a8cb790f122d1212bc2f316ca178c17582f304ae130419080350a4a4f3436a80dd1e9a032c3524257806a01642ef8feb06420bcc2f185251d62037412b85510ca90c7618c8ed685e700d41ce82f316ce0bcc32b82eb0f122cf2179c03509820bcc30885ff0c560c841ce8319063918ae1ce8ac88bff0bac17987890bfd184617984c1064200d41ce8c590982197c175431d819603748a48d7085e7016401a831d089643d2175c2eb098219e4179455181963d32179c059230a0bac26083210b722d9c179864c85d70bac8c2805885d71304175836f09820bac288862a85d715446e885510c2213042dc85cd0bce21ec41e86970c8a1044175829d077a2a7a322c6110b7217342f388750fa21304772865c8aa3130419080dd203613042f1839b20aa154432285208c231304323836f0c2106960d2891e8c231924260832101ba191c2f186108cab162462f46498c8e130455584c11d62195419085b90b9a179c43a87d10c91191e260803500b2112c32392e508051b66114827e8c8f1304190803500b2037436c86db0b9a191a36dc5b92402179a36cc32108964b946164697a7d20162260c0590bbe3fac01a41b78822490c1f882ae80b306dc02c8ae0836f130402c8b67036e016401a87890d2e0b7c5a24697836e1e2402c8657167906de02c81b716c914de29b94748bcb05940ad8006836f016432b81b7064219e42e785b90bce21d43e88de91462164c57841b780b22d9c01a8059036e142c09685e50f9e19322f2c31f215e22bc49289732766038c35b814504be1be20dbc035025a173c02c85b90bce21d43e8864c80b300d49e68059036e1a5c2fc839b0bca16245f545e5836e1e245e042e794b21e245254059806a4f340db85e50642178c02c85110d2e0b9c36a80cb01ba28aa36acc6d0f1230d2173c5e50d2e01640db8321006a0b9c065831901ba3d1418285fe85cf0c8432f839b05cd197e19087890736197a362c3190d9649ea348d1d727b501660db85e5064200d434b80590d221b063c48ad280b30c8401a839b01ba1a9436083450cb2017c3a1800100b21b2c7a9877509a1016621187211e9a278402c46c1872205dc79546a5819e1a8e530878914dd1a5e16f80348caf4b9c01a41b7836e13069e68034836f06dc2f2836f0bca06dc2604497888a457a0dbc5e5064203740db901b1eb2033c52341b78bca16e401a85cf036e179c97381bf080506de2f2832101ba00d4439887510f642bc45787d1107a4b9c7ac862711c64af4397817f036e173c43990af0f3a21d43e88c19092e195a305c3d5062e08f405a93688bf32f1c3c48bf68bcb00d42fc93cd0c1617945e0878917cd179601a85e50d2d1a469e68d850b9e30d46f487cf215e1e7495e86911a391a5e9e686779ade18a63c48dd08bcb00d433b85e50f12173c9e6839b0c521f3c857879d213a3504348c17f123d179601a93cd1ae200d433b85cf07361a443e790af0f3a4af40bf8d150e8e125c0bb86630bca3efc28d8b388d230e6c6f4865f8b1230ba2fcc60b0bf22f9430585f90b120e6c5ef45f98bf216240df839b1ad117e66b781bf8826197c2fc940b0f9e06fc7fc4677825a00d232fd09f082617e40e2940a8caf21ec41e88750fa221cc85785b90cbe06dc84e46299bd230dc8f68c608c174d6401a455f8f3a34fa0dac511150500d601a8677196100d62dd803512fa00d40da86771d621952157cde9019e0aba0dac1b50cee36a2294c7d727b506d621c8765006a19dc32b83210d22110475890f506de0bf40da8a4316da2bf4141907b0bba038c350923f0cb22cd43148b22836b00d422090f51d620f9c1b7832101ba178c0da860b09421c840bb8257019216246a38d070776262a12bc589159906d61f387470476069487381770abe14a412b81b48d2319dc32b83210d2e1a8c01a86770cae0c841f38eb10872182c87384a10e5e1c840bb919b0d2205fc5dd812b175d1a8e01a869b883e4daa34bca4315ce1fc457e46918b122b343f88c5e8cfb14342888ab08cf714342888a628cf3144451f4677a6ca00d233ad1d722b1091e21c8765048d19761908a668cb717345f34657a68200d21ecc32d07b1182e2f18b4f0b1a182a2d1c51f20a915be2d1856e8cab196c5bc464d9bd22bd2324cde914cd191e3138f588c630324a3246278192033c537440388062a922bbc7890aed0a76217829c86bf10cc1af45f98b7627ea2abc6270216155a1f2c32f07c9141e20b85f886df141c563436986de0da2021c445008518be1f5909a81430c6405041f9887a07e22d5c4350b55136e21284da871f0c841c743498e760d22165c41b0595187e22289688153042c0544619883225822f7c42d12b101be18c806e8b5706142d545dd8832497226cc42b085e10b45d044d3885610b45cf408d885610bc5424035806a02346c3858d16a5)) (q (ReplayFast.packedGroup 6 0x468a0aec15d09350a9e5998b0f0c9a2c8214dc8150fa207a40f2836106ca1664153829b05550f4e92681ea86b31c4c35e42d9999e390c68541998822057c0cc40b598d22fd46a98d11198a02d432688350b36404a156d1050f3a308a119c0511b9a1ac419580cb096a18b478b870d0465097612e93e0846708cc29f8dc11d7634f2119cdc11b2215f46e340519b9a032c1e986c905b23154119939f00a2450c2cf8feb17c501465d680f91fd612742cf805109da4f443b5423386b20edc6f487cf215e048c0f786a5257a05fc18f939f0d160854156848504650ab66f487d510061f3c85780cf1a7a390c0888d0b08aa0ab432c43599bd21f3c857812303de1a9495e812318d202c49cf868b07d61b3c1148a290e421964242931522ee16f41ac46a59a221a942428ddc85b30f4c6e680cb02464e7c34583eb05b211cc86386050d4e019216cc31f069a0b62367c17f063e4e7c34583eb05b208ce23989330c0a08ca1f9c05f00c9084e19b83f30846084c3b645af8d6e25421accd2703123672015c3590b5e4f1c2cf802a8d9337341e980cb0d830c7c058868b27f916f6345896d05fa376c87d857887a7032c1e98dcc83a703c4058816903a512461eb887f09221da21e9ccaf18aa0a0c17f83d28aeb0cc44d043d38822195410a939e84eb21ac8d885bc845b49648e5887701e2021405283311bb5089e18b83d2833317040678bc90fa6205c3d283b906720d8476d896c831f1a1c113827e823f49dc07c818d0326016c24e404387ae1d040cc80b1062e47d411e818f04ea010c08f80f3045a00822a7ce3f07c602cc861406d889a01b204cc5750a5a02643b841f3884a077c0f9449d81620c5c09e416982d205b4010406d893a167c9e187830d9e01b21e9c3d326a9120e91887410a9e0f5c2d3859f0da21b3c1a480270e3a3aa43b54479868a1c841f1848308f11abe8ff87588d4b2fd46a98c6b0d2f49ac6f4420b8412082c4134679819e2bd2117c22f0041032e0658665a6ca2d9232fc5db2689131e34286af0df5032e5b18b652712032a10dc42f0f9e1f440b18ed481972d8c5b280cb16a62cf457a821b098e0c1451f44c78436157c06e913c84372d4c59e8af5098e4d1c18f851d0b8a4d3432f8ae51bd21f3c457821b1dc23b7c56d465f885e37a43e790af115e197a016cde90f9e10bc01689408cbf25cc07185d5063e14743458ee1245a1b1435b805f0efa1c4c32ec72f0eb1187619c861c898f231c5b340cb96c62d9432e8b5316122cf457a82ff050610ac06584a716ce1d943248b1c81972d4c32f8af1160a28e40658301098d197e32f8aeb146649cc06584c781ba131a32fc50f0cbe2b5451880e7020a03742af8f248cbf0bfc06e855f098f3d1426393c08cbb2d8c9c18b648caf1ccc78a4655819e489c6f4464d88560ee419c8b9306f919262e080cf03da25b20bec2ff07720ce40be464585fe014a31dc3170f61187e2af8f588c2317049c74347851611141a3458d967e059c58b455f8192033c5184557906a0df2257c3e71935126606d8a788887057c0b08cee869f160c01282e2856b4adc396869906ee0ad488a42e385d6369211fcc83008a3092012c0250c8902d61df840f08ad009601282e305d6160c20380af02ee048c1d3835908a616e41a783b3016a1e5c03685891a0632d462d82ff04b102d600481ab1f5e16340de8bb3016a3bc2012c2eb004a0b8c2c1823e86fb1044215893a83e7126422780e10f2e472c0f98e5922b63b3a171c37d083e026c22082e287fb073c541409b87fa12bc1be8be50c76173c221809b0abe1f743e88eb11bd215fc62f409b883e48c4864854f0b3e1c7404d93b688872f94308844309123b4c2ab46118fd60e3a2abc5cb0abe1f743e885b91c0233fa257c2eb004a0ff42c1858907823ac46e940378d160cc41ea86f90df600dc35680630eb61c4c257880687fb0bac9b28610879b1c8432c83cd0d5a1a9c03183fc89cf1c841ee91188973061409542238d62139a0dfc7270ec505362ab947a804b0534111802505d606fc8b685830826314c6f487d1106e454c69d41bf837e160c5f0414d85d600941118583029911be227846f0ad1053631585b9029a1924227916d093212241a783af18e5053625a8425059a187c0ef844f0bc245b40708797091212e40a68665076647749c58fca8103113c0ef828b1d860c4407c88490ad202041784649837e2f82315c3591e223c5c2cf8fa300da1c4c3bf86c9004d187e0df8bee8a1f213473344979bd229a2116c22d00f9122621087210cb23e8c3558ff686fb0bac30842ed8522125a146c4e11a810716613864f1909009601282eb0389021e1a0844703be32f414684211d9e021a0e2c5831b9500962c1837d04460bac01281c5106e1f4417681c5106a22bc3f4872f0b1220dc3e88de90176316a0e2c42f0b9a16e40e2841124d20a7417e83b7077a37a43e787d1115e21d43f4877b0bce1cbc35b850b05de35320e2c48918410096012822305d60712176cde918c90716287862b0b12192447e81c50c3e25d439782ec8c93219465a450f8a1e18ae41b87d1213e056409c450f8c9e314a1bec02505d6160c1be447d86460f840f3437da21e3722012c22305d6160c67d85831b92143c41a88af0fd21cbc2c48583017636fa00cc3d5063208f401280190f62) (q (ReplayFast.packedGroup 6 0x21c1a180db0b7650046418cc70e661e243da4363871e0d8c67f85530c5612943c4857b1a111296107857b19dd0d8e1c7910f010e0d0c1b188650af637621b1c4130f12083c1ad92671a690ba63138abe823b06dc229811d05d22a0c538848510ca00241b0c57b14f90ba608e81b7151616ec1748a6d0cb2088455e42e988261c841f18453079a101c242833f10ca196400486a105d21e243518045157d0ba6215845306c20bfc9a78a6514be19ec39987b4823b06dc1b1811d18dd08ee2dd878905d10476229823b00120474432849b8af632e208ec72107c60f34203833f10ca325c08e84678f12115e64e858719750476a0085cb082616ec76c850908ae04745fc423b8b7612148c2823b180e331ca00892c86c706dc1b184670f12114c2cb800919fe340405784778af633e2233c5bb2146303a1b1c36301ba196435088650f121c841f1830308a60e5422b8407066a31340648f4488af31b4630833f0b0e310a1cac2830bb90e4e0228dbc86c7114c2dd820f21460d8c004858118ae1c841f1833f18710d8e2428c56823b229439988b30aee1f4408e938e86c3116c41a857b115e2b3c4528a9a86bb14442bd8db28687113c24441b7869e2d940db878905b2143c59242d9880e443c32c8b1315fe08845ae41b7868628cc51a910f0cb228c416c8a3d0d4206da1a1c34316020c0c215836316350d0e88791430cb249cc2da835d0a224e7218ec7891a010b66181928e809f013c024813c859f03e4058923d0a3e1a3c309875e855b10b448042a78a3613d2151c6d10fb907260ee93eb0ec506c628d84f28333005c00981b082eb3ebc0de8ef082133a549e54015802a0422011c1c9033206cc01183230e420f8474d8dff0c020d0c06a886502e90a862e0859483934d040e44233941a46620e9c01302e507260cc80230392343c358832b10fe18b40e941c98392066401184251b9a1ac419585530ee21db431685b50e1a38043e988170a0e35142c58d26839306640118dcd0d620cac2a9862d039235d42c58d5a8393373401186b1065618b42a981990392074e682858b19cd07266e680230332154c1df83d5036605dc36491af1f7106660118dcd01964dec0118dcd221e35b467e82331b4d05869f08191056d033620c82830c9e20d408a85bf083220d441b90af0fa225cc95e938f03d2019c06680c502b9050633a91ec80473734011872107c24462028d3e3032a0a841e581d2805700ac33682f48047008c9a18d6d004606cc0288da6824b029485040dfa7fe037c0308ee281e703cc853403da2fe23f2011d341054637340118c3315f6304c6118429024a0e6c0578c6318d6312c3998185007904960118afb182630cc1518c23067210a41df840f1b9a31742df930704b21f3c17e90af103604940a08c6b0eca15fc4138c630502058407c844b05e24a2435d41619826103c57d93070f9e10a419c8765104e206c1df85bf04b23aec3868c050d160b3c32e8394828346143cb8c630e5e12e2092cafb055a2e32011c2a31b9a008c66e8b21199e0ef42148125073602bc3b3887f1a16344467983fb0d4237a44b680450f9e0bf463a90af115e0b6423385af175904965908429077a1044682816108ee1f3c3e987d1215e129441b837d08ae31d417e81231a2245645d680f90896444435d817f0392162c0448ce70c5a146c87580b59cd20502011c0231ad900f62e0812a8047008c1518dcd01960efc01e839b015e1d9c43f871f18d20fe41fb83fb0d5a02d419c815f05360bf417f812501f20bc406c823522d61cbc93f881d0fa22024368412598d233143b286bc816b31a46a58d531a6617443b28de912da1a943e782fd01f2254445780d90d6e46448b5403d8546032c1df841502ee057c69e842906720a6c24d87cf0fa6205c1b082971c92209a011c2a31b9a008c5a18d1b178a0eec19c8433016a048c18f8d83007a187432a40b5978a346c219833916860eec198803d073602bc6bd861d016900f65a1815f02ee35d42de8e491385008e1518dcd1d220a9c1668123063e032c1df802303320e6c38f812503563f8c7eb8e5f0d163f84312815f06721b443e5881d039200f41c9419986720efc0bb815f0b7a392418e86d10fba45640cc8bd88da3105440a93af0f350c760cc8dba80470efc6e6831f02460a8c7488d53177234cc3b285d51bd217044b687cf28121a2c8578d4b03ee0e6c07181771a8a1b1401189c327fe0cdc367831d0c5a1bec9fd8d2725f204dc25946cf8d4e1ab402f83890a6d0a9e15386d1077e1b3a368ce91073604940d58e5f0d791b3e748817702be392419885bd05fe320465b833913850a9e1538b0f06620bfc73b46c982ee057c7dc46bd8d4a06643268ca48d4b3204699828305fe1922199d159229624da05acd83198a0bfc05a42a39b9a0ccc1514445888a21fc3b386a70d5a27641fd80630e2a0362151cdcd054608f419883d50d16201c3b142a39b9a1a9401b80cb1b9a1a2c19882a31ad919561cd8d7a85470edc1df8655182631d46798215008a0a8c09b827e8d4b373419883d5203235b462a82ff195d16f60bb85bc8cab104c1df8c1318ea33cc14182ff0ca916f60af8fb68b37142c09f45998162431224ec5311cdd126e23b8de91b5d115614c8826853710a42088457106e057c19c829a86cb0fac73d42ab82b2) (ReplayFast.packedGroup 6 0x8f431d81a30792067c14882290041093687d824d05e9099621182b50a99098e202834108dd08a611492c913f1017622581df22a201741bc424d85e2437486d866713b5026e012805105b20d3c27384991d621c841ee841b25c211a41ff843d274a167413292f104c6026c7f0824d1dea3f542668fda89334d9457344798c0e180c3a744678af62d52157c419055d0f6e2fd8a3e84af095c57142d987060d3c25283db0f120b621edc34f070600941ed8865080e0f342bd825687b70d3c01280510af621945714327a21e0f3459d8af11d420c9a1cac68f04fd0e0e1a78b64864f2b747218b2685632cac76e8b5c84af2cbc76e8b6e8137062459a4025804a026c12b90d3071d095e04d8035004a0b2c02882570f7a2194561838327aa0ac476287dd0fa24f9462d8587187e1c84a0742b197160ac488b839484af00d40f3c34f16c1026e0288025006a079c04d8239071d026e229847101362d820f3c2cb00a2009401a8be103ce31943f893411585079e6da8035804a079c12b93bb0069095e01281e7006a0f6c165825708ce0c9c1904467a68200d40dd872108ce317c2c391771881119e3f88ac684af079c01282cb00a200d49a0865908f2295c350831d171d079e0f382eb277600920f3c0252682079c16585bb06422adc2e78ec50fba1f4412b4327864e11a20f3c05117a5009616581e708ce35ac24c802507c6108c390910f10ca1db419f86a1008a316c2c38c3e804b00945b0449988ce3692238c34f16ad119e0f3848505d50f069438a66872743e42b743458d1202cc2798761020e0762129cb890b0e2e0a11fc64f170d079e165805103ce094c1e08d7d0cb236d4350804518ca08fc1f1834f16e1094e1758467086e0f8c1a284230e42450c32c847904a6192c3b185a50b6a1a8408684510daa18d401382830d32102c19b84710f120e4a238cd651b0a033c3b284190fae07aa233c3e30bf21c8432541e79b920b2c0288d6f17ca0bac1f187210376192c27e8467071e10ac209847d05fa374410d81e688cf2f9417583e30856119c238847d882626c42ae845b02b2274c41a80b3215e40ec0ec447185fe315a233ce0f066a04147c881cf158d115e1a78b40861305fc0ac83b7061100ee033803a859731bc0f8c28f00a207c416582b908ad06d60da849888af4eec9a084571506073c2dd8cc7180e1a444b944578e423ac45cc8587172a503c5cf42cb859607c216dd0f90ae907c616d81f0847f1c8411f43438e420f8c11fc5b1091107c643281f083631a240d841f180a20a3c5cb83e30e42115c0f88407067e119c6468587190d07c632c86a10e420f8c6498343180e329c0f8864b1bd208fc9358cbe88af1c841f18471090a0f34203833f203e126c22b8edd08fa2fe497f8c788937328c6608c0306ee31fa238cc8b08e2126c65f8253180e329c6418cc706ef033c08842538e42108c1f183410e8e15b4129837688e31c841f1864b093632fa1ecc1d708e2430a16dd10f1961061e53a8789150905760b481dc800f173c85792b3213a07dc9029071030e001a01dc419179203140f4803b02b9001e01d8006851f0d3c584427783121f6a043c6531915014602889f3010e31ba028c08700a2322a109cb23004a33d206dc7090695021e043865301b504760ef8e55051e0b6a06dc0db00a2335a043c0db010d006e13b801b23a9036e06d811d01b6084c1f1854b00e5084e06d80510596129206dc0510972036c1ec82128a9f15ec6b442139ade35c42a7910f08721d941f18d69185a1c8432c841905060cfc6af86a11aae1174067821281b712e432980da8a0b15ec560447f8af6370a06dc0511ade014406d421388fe141442a8859104e201410940dba21e2a94616865905060c0406d45478af616046ac44b980a227cc252c34f167911064528b2687b311041ec4373a7d235aa18ec3010729058628883ee81b71a842ee40d38b0615ec5b7405180a231bc06d805101a6058475b88770aea33fa0b0c05119fe014418e80db00a233b49438c0f0656154c358862d19f20b742b98ce081a70144043c34f1639014604380db02c20dcc0698051197e153c2bd8caa80a301443c48cb280a3153c1f180510846443c390876d067e418489d9043094a12e43e8847d0a1315ec65d44b9a13e151c6508de9180112966518cb508fe326223ec8b3114a15ec63e437382c221941b9416182c20baa129c2530ebd0dce1b985830b1232d21b9cb0b0af62c321a1c789198d021e1a18086823b108c2278721091204721a1c343080e108c390811d8eda0dcc07040d3a39649640788085014a113c2f0902502d20f8c0ee409d8b962d82043c0db023a18a408e8dd1023a034c043842b0b76027439083e308fa0bf4300447d882616ec4d8899102b241f44e940878b76021c390834f05d62cd45b888a511661f4423e411da21e034e069811d02c2153c1b1cdc30af6372208ec11d0f1219643508c59008a36aa08ec0d30e420f8c2a79061067e4d6c821811d188a30ec23f8c50823b10ac17f92871362151c6d140d388a6034c3c4811d036f0d3c2a8411d869e0b62069c34f023902760619205076e034c06a808503ae076c04e816882c305840b68161032e02940ea411d95ea4a1c5a940db836e047406d8a8b221e1c841c7857b159a05c474d40db823a0e3c1b18c6f221e))))) (q (q (q (ReplayFast.packedGroup 6 0x4a1c6d141a1980231f41188ca0831b0164329904500a24c1c3e888371d6e425c2bd823d1ad501660fa81a100b2194c0c68d6900a237140ab83b91a71055e9ef83ff032e4f842dd907102b2055c12481d4831b01446b4818d1baa350c62d817d196906366e28d39027f229485284e080b3068402e904f016249dc07c890700b206342dd813f063633e40a2813d0a16030c2f390ef08f504fe02c805d19f204fc6a18dad18b635cc1e38208827f35a42dd805d04ae10bc13185e70a1604fc06192fb040e4812131c87310ea22bc3e888a5271e307c0678d2e84af31846a48db3046310a4104c3b9128106861188051260e105c3e787d1115e20dc0d08653041106862bd8051034207d411e41a1a7be109c0cb93e127d201442708459038a0edc2e693990e5e06840ed8249814a0ada11ec4e118fe193c61042318ca6413c48382090af608ac98387d1106e138469d422b80ba33ea104c57b1ae208ac1b9805d0412357c61685030eca34543378c8a8457413c6b5420980a2413c66d42039d6e2a6c92c80e326ea038417e838d0d6e1ff453e41f980ba2a2a0fac1950b31078e68a8d6b048e46ca0ddca4f273d05c62868bd282db18bc531405d869a017401281f102da05c42bd858100420f8c39088650ec61a3c6ac92871b1105c6390834d00420f8c02e80250b0215ec0b88865067e30f20b8c34d00ba00942bd886518bd05b61a6802107c60174012856102c3450c2d2859f0cb21c843ae87630d0e47fc235868b021a1ad430a869903f21d3a09cce432162193a02ec021027201740dd89eb0b8e05c41f186c30a6a0f6209cc16102da078c01081390e420f8c0b081f5090a080c50e833f187e15ec76e8c1e840731842bd8c6683eb008409c8161041230b40fa8c6d183a16ec20985930e4200841f18161059a07ec3e7909f02b20dec2e785e70a164bc462f8a6d0b0e02c48758c4083eb10b401085cf10e621d485787d103ea427c0bf82aa82c3080c02e816103c608ac118872100420f8c5fb8bdb17a237a43e788af0d1e13da118c58717d108ae0b0805d178e082696e802082c30584101d11b004100ae366802b280d05860b081e3059a008409c82091a8e080c6ec4209804204e41f182cd0b0e3744101820882730f8c21180fb027108263908d291a6a37a43e7868f115e44bc3af42038eca00841f185bb085a10440fd87cf106a2f249da940b08b60a640ac9093066e20c41fa88b90fc6238c1c5909c83f716ec2c9842d000e082408a41618b9e00840fd8d7721562b340b08db083f7078c010857b040607ec8558d6e840716ec2e793db07de1f3c28891430b42167c6de89d51b6907ee5698abd1586450c6f485a10b3e4bd20f1c44d00420f8c39091430cb2167c3c281c1a3fe1d8a0dbc9d30b4505b602e8b8682d3146c1a2415d8192031c5c240fd831217ba07dc34123b605a4040c1e305d9017601085e303be112c02e93df208a241c93b819301620f8c18b849b21fa07740b4829101e60da49cf9263059d0176010805d07c6020492c80fb01fa05a41bd815d04d61d8a0aec05d02ba4962040c7170101057601083e301f603f40ae405d8042108c0b68341032a0f2c8ed8e4723160a44124816900b905b601085e307c61c840b683df038207ec0db905509f219f455b41fba2ee14820e0c44b1d8e1b5c18541b7816e1a3c875875f08f2124a0c8c497157105b61f185df032e06440e0816d26220dea08bc2311545023e376876c80430084887838280430d3404d83830246023c1c1834f05d600841a6809b0eaa0f3408b81ad064e1e245ae8aff0d2e2cda0d6cb730f122d0208bcae90f122b72047c86507060d3404d812305d6023c0108383069e0bac1a6809b0eaa178c45e83cd05d606b408b81b715f20ddc598408f81a6023a0dbc57b04ad06b6571857b15c9045e1a782eb056211c2053c5cb08c1027686091d880430d3404d809d025a0d3404d809d231200842258489036d027643282eb069a026c04e80fd01f600841a780a7035a15441c68116835b112c2118721079a1dbc2cf81ff141a209474b83e12125045e053834d01360d3c010844b0aa219648e580e11d3e01f48ff841a814f0d34751809a813b0d3404d844b22ca42da02cc5cd05e50086432834d0136008418b8021069a026c18c8021069a026c186805881031c9408b40598bc614941a7823d05d602741a782b480430d3404d80590042112c0ef808112a21b2c2118e7f00be1962040c34d0136016401083e101f21b14220840507f60de434580a708dd00861a6809b00b2008422581df0516108473f80f9137a18fc06a884905d6020417886690da63b3c76181ad03f500861a6809b00b203e4115895105d6008422582f10cd2077c211840b035a098c10186d30b3e3e045c0422b869a026c149805901f2112c1f087211d5a08ac35a840503be2e042cf8265040501be354806e822f01f4070405987c21c8402c8601022e3a6a02cc3e108d2016224dc2410d0609f202cc2eb0012172c1a7805889333fbc2b2908e88df209493b4441863e1c9438b89db00d22542010c317004110f62f1852716ea4152053c0a70db1106e1f090bd1c7a012441242d988822d1a02cc23d01ba187c02c41a38cf22d4a010c02103450ad606e80590abe3d3211ec4c5147d08a620c85bb03d1068e1e493548043) (ReplayFast.packedGroup 6 0x2e2c2fa8b7e81db4c1c3e8883709c221d43e788af0c9e02b602e865b0bce142c0568037172102b632d8be7015a2ed205ac00f00ba2eac5be8ba70b0e4a1c5d282cb01661a2428d831f054e02d4316408b97be4c1c3e8808b106e08fc5cb40df817a30bc05fd307181502f66f482291ac2059c66a408b863e00ae86783fb0055021e0078be480fb01745d44047a60e2f0a020c17b03c2463a007c00f0082011c030c0af00c100be1728d5e801f011c01780410bc62134292836f089e0d5438f8767034a0fe4070879710fe0d6403e800f0c7a1c8c24c81cd0ab501063298047008200bc00485e3073612a4292836f02de05ac2f48335029a41d2020c08b008202f42888c44808300bc06e8041017e00bc043804701be37a43e788af114a130454c40df805e2ada05fc08b005e1342045c087277602fc04385cb005e037c2dd802f008e017407c841701da022c09a813f1322306c181801917f903b62dd80ed14c103e62dd8c0b01db087c2bb40df8b7601745378c4f182e035e09785e6817f021c9dd85cb07de16ec017805d017e179c43a887b0fa220f408b8de904522f240528abe817f0fbc2dd8a89150e033c1598610817b00bc53340a5882a1d9421780ed228a0a72045c05d185604d460540878ca600bc1b785e30a4a03742e5808707de3d340648c4c810f16ec017836f0bc614942e580871a7e179c0ca88751fbe1f442b381170aee2b22043c5cb00e2021c0458dd1027e1522045c5bb07de179c43d883d09c230b2043c0711ba204fc552407180ba33fa030c0e11caa1a5443f402f805e472c92c80f1010a029422785e1204a011c1f5808a80b34f8407a80f100c2065c10680bc805f011c02c81f5005e01c406f934307363462038c04700b200bc04381f501ae3082017c1f500b2307402c80710ac2011c0fa85e3010e00bc02880bf2686078a06fceb11a3902fe7588c76805f07d42258feb01f202c42d3859f005e02fc68a4087808e07d402e808701be055c9438d2c82af31e4067887f1eb213b49cf40df99064a1c69a4087808e07d42258feb01f202c42d3859f005e34fa038c059008e037c0fa8d371d62347c9438c2680b3011c02c807103f2021c75880d71861021e2e68087086a011c1dc84e102ae20d44578779043e31920fcc05900e217340438435008e07e40ff8203048e22cc3bc872f25fa3ac405d8d7c840714f406b8647191d07fe1c080470bc6112c48c8feb01f202c42d3859f005e02fc6b541f98b7610d42e683b902ae05f49028941047a030c65185e701f202c42cd40d7853e4f7a043c051123208aa038c059008e077c043807118cd021e023805903fe021c0fc9343073635fa043c05d00b2035c04341ff80b201740438429077225046db8919032632a2038c5df27be065c2988571233e171c1fb80710b65021e02889191a19016604382cd00a207fc45288b9107a080c2708058840707fc45288b30eca021c1668051067210c45ac41ff98b2021c1668051268635c4747864c83f30b3402881930ca636120c9c3b906ca1932043c0df114a22e441e81f909c2021c0fc8339114a22d440f8733086a011c2e5844b24ee03e4058817f03260e5c1cc83b7046a022c148831705e107e645288b30fa2011c02e805108963fac07c80b10b4e167c0178c0f01e737a467a40df8412035c06f81f51909037e4838d4081af011c1c080d7195230242dc8eb1192a50041dc80cf2409035e023844b1fd603e405885a70b3e3744017c31f028a04f406f80f30d961b1c37283eb005e1d8a05fc0b101f2112c18d83e91c3e09340a2813d07f60b3c93193be80e319ac03840bd8a62097204fc5111b4501663298c2c808f07e414680470ca630ba023c059017a07e41448051051a080c22785e1018e35a41f481ff216e3d6405f80d7013e011c0ee420394d22a9c20a8eb715363a3c19c8202851b02f48c2828903f201640d28c510a0a16ec8518caa851302f402c9185034a02f4426847e83f302f48c2805903f1098e2bd8ac2817b0a344f280bd04c637141448d68851b02f4146829700a2098c1558dc518a21d942dd80c7195610e4141830107d207b481b42ab80a2105c2dd8d79191a30bc9f3876508720a0c9f285290f9e0cdc19c88af1a2e1de40ca844707ae4cc214bc28d017a35a41e18dc2851b02f41318dc5051308ec6284263817a016456040bd80b202f413182890af606944f285c915490a26144805d13ca335a144c05d0af633ea132c57b0011098e0fc89e51ae107e62bd81a58ca6002205ec5b700b2114c20981a500a24c1c0b387cf0fa61f444578817106e13842bd8009032e07e43b285cd085e41c43f489b111ea0edc3978651233e14ac416869304c6111c1d88337104e02f416886bf1122224c1448869052e1cd437e836684c7104c54c823b06b62fe20fcc051260e1f4441b8167082607e41ad8cb283f3114c046934f1361069602c81a503f108c611d8c0e834b114c2bd81a5001107e62db82310b9a10bc0fc930702ce1f3c3e89071136222bc43a83b705fa1fa447a85e70e5e1adc28582ef06dd07e621785b700ba07e476c8c0e847b10bc3b2841310e621d443d88af0fa220f43f481eb11fa49a41c28454846301740c687d1106e0a34104c05d1a0106369838a9310de305a02cd343031a01646b4904500a23adc0d08c51040f)) (q (ReplayFast.packedGroup 6 0x48c1a88f13157d019e01b85cf000a038c21681f7215e20d482483b70fba1f4484f81590b26003402e8a5d09c2297c746806702d900de0068005001e04140078037170d019e2c08008806f021c0068005001e46f48be837114a100362dd800501c600342e7842d253e07dc3ee90af0fa220d484f904902b20edc01b806700e2142c1a280a5188901c62e7842d03ee1f74857883518ae019e3e88de90c9e0b2c653930709c232842488c78806f173c071842d03ee42bc41a87e30fba16ec94f805d00e2315c60785cf085a07dc857883509c216ec94f850b00ba048c01b8067043e380a038c42d0826116c82485bb0fa24e3c84f805d1bd20a640388ced260e13841a883f50eca048c6d984911a6d01c602e89d301e61384062400d801a003c002808700e22f4c9438b9680e3003c07b8b870246003c03e85bb0cb6022c0b8831f00e220dc3e893071bd22f540668bca80e305c42708bcd0c162ed2003c51101ad0016007800500e2001c0078005017a164c55b83c101b2048c53d40d98b9e16ec1b785e710e621d443d90af0fa220f484e909f209205fc0ac83b703ad02f606e8a5102ba3d62003c00f000a001c038c4030ce616ec01ec5e710ea00be3e8802e800f001406e800f000e164c55b8a67019e3d62003c5bb0cb629440ae938f0fa221d41f685e6800b001c002800f00e201746b88765178210ec61684191916357c66b89b705ca0a0c06787cf0faa209c85788af02c6200c19d833d12e6238c9d982a901d603a432886b9043100160028007807a02bc0034043a53e17f416b8994800b00f402e80bd01b200f4003800f01760e6c3978491014e46fc2dd804301da179c28580050a1a3d8a002c49101760cc437c800528560ee469040ed90e621ec457883d0fd213840e2404380ba010a06cc03d000e01c418f90cf05261b349e385a70b3e128c34293f70de501c601e91e100e1033628d80b3219a0e6c92f8896814b143461d4071800e00f418f80708117179c43a887b107a1f449c7909f1bd202945ee40718b8e02ec43f871f088a0e6c23c876707ee0fec06c85332675010e670858119f500f66b78c57007a32c49438da8807b021c0038c57007a01c402180ed082610b42e783b90bde25040bf83ad1b69010e03882cd019a34fc021808b095a14fa021c42d1b6a010c6ef40cd885a0ee405a89411b7900f602e8581007a373c06680ed890634fa066c05d0b0200f46e7808b818a022a015c413005503163058d3e811710b46c58da11a52010e92182fd005900f667a8ce91bd21f3c857860b1c863342015c5ef0ace00f2006c00f170d001e0038d69000e022c05f85cf0b7606cc02e857b00861f3c3e888750bce00ac285810b036611740598689219a003488182da801b017466b841708ba142c457800d1ae2357c616816327660a0c344824b055d00ae085831f059a017466b84170056003602e8cd7215e173c616800d1ae102fe007805d1786161c5de80bd81661a240dd82a68117001c6b74043817a02fa01dc7cf002342bc457826d2579003621d897301da4af2003c10b0366022c0218007002200ec0068c5080cf06cc085800d059a02d43608c1e801b104c21685cf260e059c3e7821b136242bc0fd909d03ee15ec1838067001a203201dcc510b76173c98387d1106e21d427085e70a16017401b83a7183900de01b8c268023017460740078b76173c02e80070076031400880cd194206846f487d110ea14bc01b40cd802203e4209842d0b9e042c0d980fd1bd21f3c85788af213a07dc066877881fb1b0469740c5818a03f410383a7034103f66d992871975031618f80c501fa4e8469c40fd8d82095a062c3810056095a008c0f90eca104c2dd842d0b9e193c17f821b106a26c40f590af115e082c0b2815b018a42740fb87790ace03ac008814881f305f405a40cd8ace03b205ac41309c207ec41a403b882616ec21685cf021606cc02e930702ce1f3c3e889b1215e20dc43a82fd05fe42740fb84e10bce15ec28580ed007602d41d38c7a816b00dc0e2403b80561b046a040078b7610b4085805d0076263c6088cef0c224a1c92187cf05960bf40158d09000e00b4665403b836601742c3857b01f200ec05a9287130a033205ac5bb0b9e179c165831f016a033c0168111199102d628584130b76042c0d98cdf016a02cc3e783d281f3017407c82cb250e33b207cc42d00ba0c7c0158cf719d625040598689076e09fc52782a68017030c00540b5882642bc0fd80b480771d9420985bb085a173c4398875047a42bc10587d1213a00ec0fb40ef877203f2076c8af00ce1d943bd87790ca203bc41380ed022a0cf43e440ef850a0a1c07740b5885a173c84e80b503ed03b63b28115104e0cec0c5404398ae022c038842d021603e46d89287128232e41dc80ed1a8e010c6ec40f980e210b498381670f9e1f444d890af106e0bfc84e84e102fe32c41138d3e81db285c20985bb085a173c16680ed106a20dc85787d1213a07dc0f485e503d503b6216940b24d213841db82fd1a8e119420287b0816b019c28a885b001b1ee43e2800c815b104c2dd887310ea21ec85787d1107a42740f483092815022e00785bb010e02d404580b5001e03b45c48bd517d637a4943842f0f9e1f444a088af10ea0ee405640ed816a003c983857b0fa220dc27080ed04a6) (q (ReplayFast.packedGroup 6 0x103c02983b906720332049c0ad01e2101c091862b074e035c04980f515b6463456a8adf15ae10a448740f5815e0e9c31581230f2e1cbc8e5817f165a03d45838b0b04ea2baa07ac83910d60bfc40e8ed115ed03c625280ad880e048c31580af074e02b42a7857b195634e467c864518a1031672183b924da42bc655855718a102b605783a70c56048c20380c501e215ec5ea8bb717122eac0568b9881e30e9c091822c818b02bc015c02b0a8d02fe195851b0d1202cc0d8889709ea131c3df925e816b491488f807f80fe04f2056c2ff06d900ee1ea8760805b45b41164019810a2cf2006d341010a035c59e800d010a006409183828033021417580d716c20214016801901ae2d4c06b863301e1006601680850042003400c80d7074e00ec1658aed02722c5201dc085003200341d385cf01ae103c01d80ef165500ee00c85cf081e03bc016800d01ae02141d38b03250e2bba016c0850042035c58e8085084a008406b876702ee3f1c0b38b5e801b003404280d716cd003604280d7167a021406b8b53015a003418f8019010a008417580d700762c7c76e8b15025a00b4576403b863e0064166808505d6035c01d80b5166204b40168af8807700640428edd0af6035c59684c116bd0036056808501ae2d9c04282eb01ae00345868b4105c64a1c05f8af8801b021400c80d7017e003459d8af1007637a2006c019010a02fc06b80c500420b2c0068aec817f0cac05f4019810a035c5708019065a182200cc08501ae2b8400c80ac81e3035c58840ad810a0e0a00cc08501ae0064195831f018a024a00cc08501ae03c400c802116390066426808501ae2cf404280ad01ae2d9c09f8019165903c604280d7012602fc062c08501ae0a3c20b80c501ae16ec41b87d1034607aa062cb3d01ae193c57a40bf8d62021401082eb01ae154c0bb862d1f8e0b7406885430b022da2056c2eb03cd024e04d805115b1021600282390015016e6bb857b1af900e676e8d1280570fac049400b805600e4059800b1ade00bc020d2f1273d00e6005802b1aae161c6b4402b896a0012005c03900160014212862b0ece00ac19180b3085a173c2dd80c5076e02b404285e68057178c0db400b800a0104188802b007210b42e785bb001602cc06283b7015a179c285805a815b21cc43a90af0fa2427484f817f02b20812005c0410072001418885cf0b76178c096851f13a64a7c2f380e310ea1f44005938e808300e401580ad0ac200942168413000a01042858223010a0bf422d88370fa2370c9838cfe815b0014020850b04460d8a042c9d30166142c002808500b7063c1ca90eb044a124a015c02b00720104285842d0b9e001421287950952164435986ab02b205ac0598389213e26c40cd87cf05fa016c8578908805700ac01c4085885a104c2e785bb076e49e40a192048083173c2dd80ad0bcd00ae0028553008216ec2e785e7085a372404282fd08fa0edc1eb802b06be3552042c9d30166142c21680c5076e1a3c13e90fb09e5010600284250f2a1c7c439887510f642bc3e8883d213a427c824817f02b20edc2ad81d9040a049201cc0390646001201cc0410072001408f8be48083001409680398072010407e8be4808300e40028041069a02fc5f2404180722f9404280408187153c6b540859ade07d40598005017e105ca0080c30c860212061c87510f61f4441e909f08b205641db907c80830014061825d27c2010429c82488187364c2c08dc88127024c19f40398072029e3158004812702cc01783c502d100e601c8093000901666ab85811ad5010612e93df27c2177c02c81110b4216b429c83f7080203d4020805b1d3902162dd80050bce142c0a2814701e2030c06a808525ee481201cc0a7007202c400286b10c5a154c16e85750d1646dc0bc8d568073001401c80bf175100e600285530d6218b416e81b3021602c42dd905b20863c3409780390bce17342658d94825f16ec43a887b0fa220f49c7930709c213fc69740a7800a154c3588f110c5a167c29f87cd014e05245d4812f178105265e9850d179904be26c84130b76179c9dc887310ea21ec3e8883d213e4c1c22c8b9917d603fe1a880fe822b109c26c93df065104460cb81d481ff10e43b280fe81fb03cc00240fb879603ea07cc2eb08ad03de20b920a81e718ac0f9409f813e2b02076d3ab0c4100e627d8038814b10b405240358ac200d2075c1e1068d00fe0ef803e81d31ce429b40df859631d204dc34d013500961a6802481b7055406d40d9869a07c206bc1b3069d0336218821c818b104c49140398072385a05fc11f00a100f61f481da800b0014758803c817b1444159403d807a001402e83e9083e38349b5843f016e439c347909b039209ec929917a807b00f49dd8004807b00f421e408b8b9e5034983403da6820012017c689054d00460ce90c4801f15ec6d1400d8c9e004441a40058b7600340078673000a100c01e4005800a02f4057808a800b003c0068bc1000a038c6b88973005e1f7205ec00d001e19cc045800501c6017405f80df0f9e42bc4b981f71ae210dc0918c8a814b10ec21b8c94811700346b7408783b601c60a5817a80cf16e4271403781623bea006c00501c601742dd8413001a00dc2e7842d0b2607dc3ee90af0fa220d484f938f2092116c0338de90c9e0a645448a79157a) (ReplayFast.packedGroup 6 0x4b404c80591ae20c1406e80c727ca1f4441b802d014600240628689134e3502062c5e30a42133a051c30527ca1f4441b802d0af616046a48e511b3501660178053012e00ac43f871f07361244350800901461e248bb8058814735c418293e50bba1f442c083f1106e220401683b7067e34aa04cc02b0bfd025e017805300561402046c5cb0b9a2dca029d2e7008300ac020838f005e014c3c48f110b8e15ec6e24053805601041c793651e22171c2a74041805e02343c480530082035c589404180a602343c4802f00824eac9b281190b764f6c3e88837005a321401584910ad6099465d402d877200b2046d36500a6322a03dc78918b1014e9b280530f1201ec04680d715e102361418041060210549b2807b00a610e43c48765069a16ec9ed80c7063a14a43ea81ed0d420ce440182a906a621fc0bb8fb907aa2c9c2c48d1680f7014c3c49365185a0a0c020841500a610e43c487650b760c7429486a106724d94015887f1ad234542bd808c80a7014c020802f26ca03b42dd8d7100f609645b34053805e014c62c408d8ad60022029c02b01ba0a0c0d98041005e4d9407685bb27b6031c18e87d10d4220dc43f805308560df470581ec80a7031c14184150b764f6c3ea88030552085c3e0802f1ace1e346bc85111182014c09387b301ca161c04b408b8146088c29082bb281e47241f24041805e035c04c80e301a60314015841701d2022c98387cf011a1d942bd8009071e15ac3518041017f0a0c40c408d805e026407180d701a603140158abf155a023405f8009071e15ac351934f11ca010205fc02f017e03a6017841701ae034c015855310fe124435186a100820a0c07487650f1220643e7811681d32afc0228aac81c7035c0158eb10ca6038617580ad84c62902050c3d700c61d8204cc02f01ae028406980c500560b9c0568009071e0e6c2b586a30116010498380990f9d034e0158a390f122912062c02b030d026606e84170506026440c82e91c1502b601780ad017f15ec04540ad805e00ac2a98491008202ec721872f0fba3c543e881168143035c01593bb147d02663b28437082e026498387cf153220641418a6681332a6c534896f0321022e0158aa70f122b3a020c02b15421e2454a402f805e00ac2f1804100da03741b7852500c23d34032c0c9018e3132030c02b158d010601584af0142461400480e10d6e1e5c397916d089e17840ef8099011600bc1a68e5500c21a7403280411961028604c802f0056178c08281cf06de453a04cc02b005e2b1a045c4af005e35ba032c425197a1c1c8e9405388be11ea017d365005e024c05780c2805f014c426802f005629ec01580530c5621341d3802f093e2a645338375156d014e017802b0126048c31583a7001229ec54c8a510c8a299a017c02b012600241d380af0c56048c017879701c21cbc35b80410be631ec5ff8c9f07723ba2020c0410af634e2020c303077200b441c883702fe1f442b480e3062a3b94622402f8056024c00483a70c56048c0178b9718f60a945ff402f8056024c00483a7015e18ac181802f176a30743f88d2c805f014c2bd8bde805b103c94a402ba68201940168629005e00b401593cd004a33fc01782f907ee1d9c032802d279a4614269804102fe2f940458dc280cb00b46b7404185f20ffc07483f70e7e3e2c04c852d0e3a1dba017c02b1b9200b601680410f1200bc03282eb090a3402032c02d00821e240158dca805f02b4017806505d500be1a6802d015a035c09680410f1200ac0d6857507d64e7c34586c1014202c41208a4f1a9e43f401783b90af2367a020c02b01f202b402080658aea0fac9cf868b0482431c239805f0c0a0192056c0ad05d602b42b580bf1e2216842cf83930ae902fe0158025015a15ac2ba83eb273e1a2c3b0876322f6004c9e840ad805600b402087891b6e00946868cc101ae06b408a80ad18ce12d405f8dd50b0e367a056c2ff050619241988e76805b048c015802d0126079a016c02b004a00b40498cfa805b00ac016862b074e024c6b583b5195a369462983751a75024e15f82f907fe0fdc07486cf22e617da020cd6b00574d040158677012600ac020802104250106049804100564114036848317ca02b48a186590e420f8c2cf81c12785024e049804108c60104822802b090601b40788be501a60312078c4830e3e21fc5f280f10e5e34fc78a8d6e81e301b43579406818b351c5f28c5f0d2e36c2020d3410082024e01583828083024c0158629008102b667a8cd10d2e3052049c02b01260f5c3a0876908fd024e01580930b8e12d438f887f0ece04341fb91dd0f0a169c8bb933a812701040158093018a02b41a18be519fe370c069d26d1a7d03165cf8c83059649b465c40ad97ca02b467f8c571b52088432c40ad818a34fa049c05101e615ec65c8d470326317a038c19900e101066b7802ba68200ac3c4809301ae2d9c020871f22ee024c02085c710fe1c7c24880ad0175010601587890126034c01587890126010428d80cc8083024c0158789008203362c0857b1b3502ce331858c80571294015871f22ee00ac05d887f09221c7c2e38093015b158499d853305a615d2020c6890166010427a4093815a024c0f780210ac2048c31583a701ae12940d58b09165a06247218e5f0fba1f440668b1b1bd22bb2066ce430312)))) (q (q (ReplayFast.packedGroup 6 0x2a5476e8a4a80cf00ac00685bb00a200ac033806d085e0ebc039807d098210bc2dd85cd005601ec1b793b880fb0144033806d0b7600ac21783af000e04b45b240738b7600ac21783af02ee01cc03e81671f8d01f6520823b15ed01ce003838f025a15ec5b6406d80ce01b407c858309822d12036c02b02ee02cc7e340678056001421283d700ce001c0158005025a11fc00c40678b8e1c7c033879480a3035c0058b67000e00ac002812d00a100be2c9802e80d70bac004406786ae1aac031926f0ebe1a0c24a406585be001a02cc12d000d014e51b8135165501460058dd0808f4b9c0034025801600ac16c802516750106005802b177e2ec4012c4ab0201003e005802b1ace347c2888276800f035c003800f161200660158005010a0e3a007c00f000e01b4584400f800e2c2400c800f0056154c0024019805600340238007003229ea007c00f0082001c01280510af600ac09a8ca0808f001c0354041800e002c28440198b76042c2e68007004a014401581b50bce21d43e88099012d003e003802b001a0d82003c0d7000e0094028802b001e0064020400f801e3ac400c805901c100660158005001e1074012400f800e0094028802b0032003c020c13516a5003e003802500a2011c0158005004a0144020883b1066001c080800f0aa636a2007c10b001e0e3a023c02b0b9100660298019004a0144003802b010a16ec002838f0b9a011c2bd85e7013e154c1b74053967a00ac0428aa4803300ac0068065147a006451c8ac3250e15ec51885531481011e207843910e621d443d87d1107a4fbc22d80ff08b1003e0158101001d001e06b802500a2002c015800d0b76001c002838f0b96014c0338073008e14442a98dbc80e700ac0068553005d019e2e585bb0056002c006807d06ba011a029c02500a2014c003c5bb0056002c006806516ba2914046800680a700ac006802500a200141c785cb00ce014c036c6530049019e00586531559014e015800b001a4d5c6b385bb017a11ea023c02b0856040a012c02b001a019c5cb805300ce009404d80470056035c56f813515b1011e06b8a2e804b00ac00280250aa60094033802b000a014c21c838f00da01cc887802b000a0c8400585e30116011c5d3820f174501ce01581010af62f52023c87510f61f4441e804706063a02036c38f0aa615ec529405380a6019e0338eb1005601b400280d701ba3d642af8a3d0b262cea036c0670aa60092033c02b01ae0194040806d015a028c033807305c5028e01580d7059604d45834081804a0204015800500ca002c2f185930116030a040c02b000a14141c7407d801615ec56740738056035c033846680db00ac06b800b16ba2c4c0338a44804b00945f2405380162f9a021c7d113490106207835a804b010406c80250086008401580670af6014c76e802b00ba108469a8f751b61010e020802b004a002c5698edd153e0d04010805d0842236c021406b801632ca030ceb100110106020806100ca01ac0368ca300e63ac42bd8ca080e700ac2c98c8880db0b2c015813480d7002c663406180ca00ac03380d71b6a2d6c2bd8005096a36c2029c00b1b790106541804115563ac40328ac3008715ec5664041957a00ac00c8005084a019456185b9005e3b74548840f0af6010c5668b750f2a1c7c3558a9f0d66018c1e7402f80162b4a00cc0d71485002e0158019001600bc02080c4805f00ac006802f02460312017c00b059600ac02981051f4200bc03e40538c56031201ac4210796020407d834124e2476c117401980ba0d0c010400b81ae0064015800b006a0034287403596ca002e00c802b000a002c039916d109a21dc204400b805612bc005800500320d34227916d084a01b43cb873700c10066015800d018a006425780a7006a0e7403593a10012028c02940a78056029a062c02b001a0312051c5cb081e00ac0778593146d0066257802b003212bc066802b014601ac0028b3c819b12bc6b740c58bc614941b7802b20a9028e08280a28187019406140a38b1e2a9204ccee5194d025e20b932280f7290c1828afc80cb00ac1758321000901862f0811c80b300ac0064035805600d2029c02b000a2b8201ac3db025100be0738a8a8057014c0158629006900ae017805300560dba017c0530056178c02c802f00420d0c06e8065145500be017805319fd00d602980351add0166030805380a600d4015805910ca0084390848507c6002419f80350a8e1e24066405980a600d40178d010f12335a029c407006a00bc01580af012611dc004403580a64ba40298021005e00d415c83dd02c1014e9b2802f19fd01064268050805f00bc3c4804100a635ba017c041005e3742029c0d700a6010402c82eb0af62dc202cceb100a601045b64053a5ba014c020802b1d62194c04b8059013201ec5c74099a60e1f3c8578971180e01ee2bd838e80b30104017811300b202644d287cf215e01ea04cc0411b61025e0208be527ca1f3c8578041005625c404b83fd12e5025e020802f198d01ee7628be880b3010465c405380562b1c020c04100a600bc06b863709490106020812d005e014c02c807b18590166051805900a6010404b868901320fac8bb93f3218e1c741f940998f12030a04bc097005e014c04c80c70056010409680dd0bc614847a640a3812e00ac017804100a6) (ReplayFast.packedGroup 6 0x22043868f17005500b606b8429077200b44408303010204b4069405d806a00ba028c41f065e387a007c05b001e0174011805101f203d405e83bd00ce443c08080dd019e4382033c0230366143c037876501ea03e421483bd01460ce4033839b01c203dc03e4067804603d407c842900120614399806680fb046c6c04067804604ac2e080f280a3014402e800f00b600d4033807d010a02b407583bd085225b4053408580b601f404280c5011a031c08980ff109a03f2042c05b00fa0efc01a829b012d01f60d980350046021404c8415028e031c0af81e50f9e0c6406e80be80cf019c192807c80cf00d405980eb077a10a40338553013502ce01a8325036612d42de405180ba003c02d82fd00a201f418180c301660532061c035025a04a2059c4290d6210940598215018502ce19c84290d621094065407d8d62109401a80e501320eec19c80b300fa10c4061821501970b0c14088132412141a061c3390776105c382897b019502ce16480b3042a0a82028c03500b6014405780cd0672037c0618085109a1054063815f029201ea06fc035060a025a066c099060a02b2057c0e5060a0232049c0dd1e8a01b606480cf011501769b2805a808f008c005400f80b64d94007404381f203a407780eb1cf2010c3ee400f8046009402d8093001e04b4036805d012e011c03d809922b2057c20a80c71b71011e03683bd008e4ccc1828835106e0ab485787d1001245641cd818d0199025e08180ac80bb10cc07a806f012e028c02e876522b20ce414d815f054501b6432803501ea01bc0a080e0801f10cc007910f10ca00d401f80f501c20ef4033400f812610cc007839b00da0264051809b077a04a4033406d836605dc0c081ef02be3ebc4e2868b1f0601b42ea915904221f7439787d10eb2049438680e7066603d2007c181086606cc0f7800903561ffc3ef881f015e3e1c99091b502e63ebc0af809901be028c1de8413001d02be03685ab01be039c051406d80de039c0364093830206cc0f780af080e024c0bb81ab1f5e05560af802e829b04b40774149886a032c3b288eb03c9051e0af80c71f6e48cc7a24145800a05dc0d741438e2225ca09fc5c50045033e06380cf01e504e614a80c712a904d609a8fcd09923f4209ac4bd09623f3a097c48b227642e2094c0df0606026205fc0e500fa021470580be824b037c98380d2824316fc6c4411f823e16fc06d411f88263b940f480a702ce036a08ec0b3014e0ee4074411ba412025a08cc3c91fcd045e0ba81c303723bd2009d1252596007c00981db03aa0f8c0bd41158c82046a029c5c5094e4d340294111894e171429881108227104c25d40f787720ce407b85bf138618640164101806a0402088c26913fd040e081802b02222e3c08985c3271a31b421d93a918ca50242e08c4c822700ac0818111171e057c1a681b302ee317c983857f0b161f3c6328c41215e044c612915914fe31b2089c8a30e8e31b495e817f23f205d429684df0bd504468cb882118a2465c2c58c3a8207094401541018046025a065c15f05c20ce40af87a2800b001406540ff800a31a207ec0051d0503ee002884281f3001454e40f5800a2aa2079c005157503c6002878a81df001464040eb800a333a074c0051a6503960028d1a81c700146a940e1800a2b2a06dc0051b5d03660028b6a81af00146a240d3800a32da066c0051bad03160028bb8818700145e240bd800a2952059c0051ac502b60028c12814f001467940a3800a2a3a04fc0051641026e0028d048133001466e4097800a29aa046c0051845022e0028c4a810b00146194081800a317203ec005192101ee0028d8280e700146dd406f800a2b42036c005198901ae0028c6a80d31f8c2ea925680cf104c38191ec80cb1134987405d800a2aa454e83b9151d014e029802280b700146e64023800a008a029ca7f006f4e0c02982511ba24e0c5f293831b5237a43e78037215e23ca029c0532706372202cd32b223e491492981d480a74e0c2e285f10bda14642d3805b00a637642be8da080a717c428c938300a6016462b405b8e3e4cec43f405984a24e0c02c8be50cae34fa02cc5c5012218347d186830141014e60a8ce9096a15f4683403f807e01460028e86808f00147424041800a364201fc005155229ac17f8a8080730cfc2904035800a2dda017c00519f900ae0028c54804b001469e4021800a2f8a00cc00501ce32ba007c303085639b4727400d800a0482005c0051589001e6b680058016077c003844b000a00ac02e80c505160c4c0108085084239fc719806905ee01bc75c400b8056001402e910f17ca00ac00280210016006476e8d3f000a0084015805d001a001a005c02b000a0174887800b17ee16ec0028021003200ac042805d000e0c3c005800d004a003c5564025800a00840158085005d00360758034800b00ac0068005008e0102002c025000a014401f82310071014602c8041800a33fa01fc005151500e60028cd6804b002c680800580ca00ac006805100ce0094002806b000a00ac2c1813f00a50016003802b000a006409f812d007204d469a4039805604fc54c402580ce014401c80f90b06009451c403980a2019c20b85bb0b9a001c015800500320c84096805b0b8e1c7c01c803f01b615640ac81e906de0aca01cc02b00da04d401c804080db)) (q (ReplayFast.packedGroup 6 0x9c212802d0a32008400384a7006100a60118025000a009c09f85ed0bb610943b7802d0a3200840988007006a06ac0a8811900521004018827304be3f22018c1350b0a0eca014c025004e04fc21287710d660c8c09b82c7058200a41358030805b008c0128027084a04fc0164021809a008201ac075235a22c40d4402d8ee217b43d09264804f10943b380350046109401685db0086009c25380870289010e0ee81af000900e69bc8022806b008c9c984250ece00d2013c32300aa009c0274035827e008c0128519084a04bc01685d7000e129c3ab84b3223e4cac02c802fa5aa00d2016c13f0bda008a015c1d5006900a6191813722a9009e19180d522660052012c5f1004500868508115091d003e011800e803b4d1c011401b8966001e0008d928007122c89d8024800300841f58001000617149c484a7271a4d342f8802b218e1d8416980070dda006a003c0290002000c410802100561d8c38e848b218e17149a6938d0ec20b4c2f8850b270609449c484a7000e29dc3b886f30012103400e802f0afa0104560401d85fa002400e808901ba2604013402b8002000c2e285ed0b5217c400386850cfe1ba42e292610ee21c4c1fd8512804f348c01780470f9e1f5485787c11c86049c5264021a6ca00040019389094e1714003868b004e49843b7873100520084088826101764cec37685330a6a0b4c015855b029e05cc02482788057293c73a40298002465c00140218002000c25380210052009c00292610d4e1ab4068802b07121614004402b804e1a2c3ac40298002000c01392610d4e1ab43458759071200a424593150c2e145c16a8e9480530004001802724c21ab435384a7005a1a2c3ac838902ee001c00280210056145c1278028805700249b381350afe3632013c0010006129c016868b00424e24003871f02ee009c12a825b0de600a489d91b701ba12cc068802f1e663cdc775839f1e69009e00080030b8a1c4c38e80070072017c0158026807300040018007005a1d4c2e2868b0ce23ddc01c40418192031c62340398002000c2e284a70e3e05dc9a691970356491401ac117000900b6016800104a2000a016c001000600b40028517094e17149a68821035600fa016c0010be2000a010c0012706000a000c0210d5a1a9c00080630075000600085c500421ba433f805f25320d22000c69b0046008435886ad0d4e018c35083a7000e0374005804300023d4c7ac877501e201ac039807b117601142364021804200b419280348043001c011851d24c21bc43ab8020805b01043b885c500a200e438e868b10fe0f34050802c8083014402080390e3a0fe41fb83d5004e018c121402d81ba002c021802c8073001c34586f101ba21fc1e692610016010c01683d7007100b60bb802c80a3001c34586f1006a0144047876b07f63bca028c00700a21714306868b0de221fc1e6805680a3001c306868b0de221fc1e6805100af1484256800b0086037402d84e500ae019a02dc521095a002c02180dd00b6135c02e80679e9e3d247a88f2b0c46055407d405d82ee494c4d390fc80b7002c02180dd09e2293c1e28f4f1e823cac7a58eed02aa1202028c00700571dc41fd802a808f158c0f586110241010638983490b421daa01ac0071dad00ae34f85a90bd9001e345800680431d449e740078042001c015800307aa1d843a393671eca0102015c02100061304003802b07aa13aa016cf2b02aa027c0b380d88057199c01080030982001c015803b0e8e04241c3402b8042000c1ea8762804317c4003c6e1000e000c28e93890a2e01dc01785c510fe00ac38e848b005a196437286e7006a12cc8c1880707d600140bb813507220324221400780561c7401686e110fe1b9437386b7266a0e9c00385c50a3a4e2428b8077091600bc01a802107aa1d8439787470012094452485d3008e2994552861b0c61011e05280ed021e050a01fc177233500d69a691e6805f04e4a1f4021804241a2003c3d50dce1b8432c887f266a001c011802f084a05dc002800b015200ac38e86e500631d848cd8063074a0ea47674007804600ac38e8521095a1b9c370800b01524cd401686e507ae269c05087610d3a00d406e8031032a252c0034035884a02dc1d18dda80630024005803f008603747b68f6f1ece3cf431180310aca3d7c87d8f6880571b8443f86590dce504c78b92610046000c01783d7067e00aa017c0dd0016010c00281771e56024c0af80cc805b1c74137402ba4c2008c29040258e3a4982010c4b1097a41b2003c00700863c92007c0350015000e0078003000900761f581c904f5006612f82f4800f00640104003808e016c01283eb2776042c028800701ba00747389169084a1ac4096810b064a000c01a845100562dec290868d21b209f47f6853b221100ae1928003015602dc7f6852108160b0c1a5826b118a1bd2003c10b000e0c9426d8105111e3b9c7774007a776014401a802d0056001c1dc802e80a300d408580510c5600b40218123020a3c9400c802f000e0ee40624051821618ac06e4043821601b2016c10b01ba01b47a3402b806a042c06280e3015e010c18c8092804b011c02d8051000e0174028803507d61a2c514802501d2047406d811f08523aec3e8870d106e3c5c440808a804b01741f5868b145226943e88837005a009421483b91d76) (q (ReplayFast.packedGroup 6 0x14042800900fa004c00580770002003c00b8099011a05dc08b87a10a822f7c01080dd03063cea00bc00d001e021400480130a8a002c0028753007d002e0098005002e00dc0058ff3001e00340028013002e466c00f91fd0e3e128200bc00d0006169c2cf80850012004c2a287530aaa121c000807f096a21fc00b810d0c2a0f543a74013810a01f40d5801300ee0f5403e8005010a0064007803080330034042807d0b4e41cc0d784e50149004e03b808500fa27a441281ab000a008c006808500fa06ac0098001013a001400484e907aa12843b083ab07521d142bf800d0ec21cbc8638085001201f403f859f17be003c048871d100e0bf419a89db05f61adc00d8d711a120efc00c4013801a021403e89e9014a00a48ba801280470f540d74021801a027c2128041158d000e0018076803b00543324017896a1ad200ac077002e4dd4016808f0f4209c405b8014802f0fa400e8021005a005a00ec3e900390086010802307d21d740ee81db004a42fc01440238ea2024a010c02109ba01da010c661005a3c1401e401d83ba00940ed401380aa015a005c00d00ce002c00984df00d602840304013802640c2005c06700b600340d9800b00a200249d380888017019c246800300ce00340d9800b00f247f48cd40038002000c291401b887601a423a401988260ab42bf8bde802f1d843b19367009e006a00ad24500c5004e285807680231a6c0d5400d800601da003c00f02ed000e0018007002e008c00a8013002200341358018801b01ec0148007801a001a00ac007004601ec008806f23ba444c2268065004247fca308071012a0fec00b930d28450036009807b00bd001e003800380f6000a003c007001a005200cc2c50039005600c8016801b004c03d8038800f001c336807b236e180c00c800d002a005c2459427091e025c02680a2802f01ec031401580f6001c8db80190cda180c00a848b00c5005603d91b7001a025c00a801b284e123c0158f2300850056040807d00f604c40fe8049006a005c2478956800f004400380150262235a00ac019000e0b34301801300f6004409e802703be005401740278c1a004c008813d01820064022860300f6009c338801b0916509c24780470056010c1d08a0c804f18340098011027a03040118019008a001403d80b5008e009c6e14047810a02048a0404580f6012a003c019008a04c403d8007026201ec00884ee808b008c00882f5196100762248c568033006400e813104be004401188d71961007603d8013002204f495c801d008a001200ec1b30026004409e92b90d0e01ec014848b284e123c0158043011601ca00cc01100f6011c00c806d003a0174029800480bb1a1c0d980290916509c247802b011627a200cc01102620062022c2bd008a00a2023c023010d004e03d8137014e004c04280a9014e04dc017c07b000d004e053813700f601d404080290026001e02e8047000d004e89292cb002600ba043c0871add02a69fc8028814f01ec053813700aa04dc03d92cf014e015e7838057208d029e97c808b04cd012654b82450092111c0cf836a814b27a48064007800e0172051c9e90055001e003903c80ab011c02a407387aa2832028c085010202e2027d0bf03b9012e058800d07d60044025400d8162004400d887d00e5002e00580510019002e83c804f20fd000e001800a814350740054025804a002a01ac0350015027e9c8800a81372084005405380a6002a032c06500150266930800a812f1c3c005409383a2002a047ca77001502369c9800a81174ea40054089a6e6002a043d35d001502162eb800a8103170c005407f8bb2002a03ec5db001501ee28c800a80ef17c400540758bda002a038c5c500150036006907680df0084086406d8cc246dc1bf82f480d73f642b2902e803713c400d405f8cce00e688e801100f201fa01bc089038e019a019c68f00e9008e28e8022805301bc0038057207100460119383002200e46e440118662003c036803300220bf42098029055900ce019803717be15fc008403780461584410871f004600dc191868f09421d641ea805e806f4d8c0114011801e008c03588a3000a01ac03880b10046004401b4071866201b61968d6e80072084001406b80da001401c80230066003c2f8806b027620840ed8071008500ce1988023064601dc0999247040200e42ed81df0b8a1d9c3b8876f021a1c4c019815280ef08dc011405580aa3c0a02ec05d1e0d01d605b917707d61d840ed81070c2501ce1f5827e80bb0174780406f9e06013c7804015802a123a036c3eb000901ae28c85f080cf3bfc0de8fd880c7018c823804f2079018e02a805d2071017e23c875324c2043435a86150e9d001e265800680bb1324003405b8b0a001a02cc57d000d015e25f800680ab12f40034051896e001a027c4b1000d011e26a8006801f129c00740458c72509a00fc01f03a500c64f49198805b4de4005400d8986001a005c023001a002a013c58b000d00960a5868f004a072c1f39303037e492a012c0250c1e052c08380830ec20fa41e883dd034e197c0bb40258ec60fa41e883dd02ee08cc2e1849c8043008c0128519004e00849bc924480530efc67f4021884a1d9c01380b10046008425381768043008c9bc8027016204fc212876f000a00a40108757233500860118025000a) (ReplayFast.packedGroup 2 0x807100e900060008eb10002000c042801500fa0044000801d002a001c8cd400387ce000600680850012000c000803300b2026c6e1400380160014001859f0b4e01dc26b85550e3e0016007800b000a02140bb801300fa002c04281ab0106041c99590fd0d0200ea009c117248a137c03b400b801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33742 : (runProg 6 (evenMask 217) (s33742,get4 s33742 0) p33742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h39 h44 h56 h80 h84 h102 h103 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33742 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,(R (R Z7409 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z774 u80 80),(R (R Z4630 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1490 93),Z5424,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),Z6030,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3773,Z7699,(R u65 Z128 65)⟩,⟨Z1042,Z4821,Z1042,Z1042⟩,⟨Z1734,Z5527,Z1734,Z1734⟩,⟨(R u124 Z2662 124),(R (R Z6318 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z348 u103 103),Z4080,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1204,Z4966,Z1204,Z1204⟩,⟨Z1945,(R (R Z5631 u39 39) u103 103),Z1945,Z1945⟩,⟨(R u113 Z2921 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z518,Z4422,Z518,Z518⟩,⟨Z1360,Z5211,Z1360,Z1360⟩,⟨(R u44 Z2247 44),(R Z5743 u56 56),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7030 u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3581,(R (R Z7428 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z907 u20 20),Z4672,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1531 93),Z5448,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,Z6086,Z2522,Z2522⟩⟩,⟨⟨(R u84 Z175 84),Z3854,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1108,Z4848,Z1108,Z1108⟩,⟨Z1800,(R Z5552 u102 102),Z1800,Z1800⟩,⟨Z2734,Z6394,Z2734,Z2734⟩⟩,⟨⟨(R Z374 u16 16),Z4194,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u84 Z1238 84),Z4986,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z5663 u102 102),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z6873 u128 128),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z551,Z4468,Z551,Z551⟩,⟨Z1396,Z5234,Z1396,Z1396⟩,⟨(R u109 Z2314 109),(R Z5785 u56 56),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,(R (R (R Z7081 u16 16) u80 80) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R (R Z7451 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z969 84),Z4744,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1582 93),(R Z5469 u56 56),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2556 113),Z6158,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3892,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,(R (R Z4876 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1828,Z5576,Z1828,Z1828⟩,⟨(R (R Z2811 u39 39) u56 56),Z6486,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z402,Z4316,Z402,Z402⟩,⟨(R u93 Z1281 93),Z5006,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2150 44),(R (R Z5686 u39 39) u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3032 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z579,Z4531,Z579,Z579⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5260 u39 39) u103 103),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5818 u39 39) u103 103),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3395,(R (R Z7196 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u1 Z90 1)⟩,⟨(R u84 Z1026 84),Z4802,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1653 u80 80),Z5493,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2604 113),Z6238,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4019 u39 39) u103 103),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1170,(R (R Z4929 u39 39) u103 103),Z1170,Z1170⟩,⟨Z1854,(R (R Z5609 u39 39) u103 103),Z1854,Z1854⟩,⟨Z2869,Z6606,Z2869,Z2869⟩⟩,⟨⟨(R u14 Z472 14),(R Z4354 u56 56),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1328,(R (R Z5030 u39 39) u103 103),Z1328,Z1328⟩,⟨Z2189,(R Z5718 u102 102),Z2189,Z2189⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6962,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4576 u56 56),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5286 u39 39) u103 103),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2424 109),Z5915,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3464,(R (R Z7301 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3538,(R (R Z7413 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4635 u39 39) u56 56) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1496 93),Z5430,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z141,Z3797,(R Z7758 u128 128),Z141⟩,⟨Z1065,(R Z4829 u102 102),Z1065,Z1065⟩,⟨Z1753,(R Z5533 u102 102),Z1753,Z1753⟩,⟨(R u124 Z2671 124),(R (R Z6342 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4090 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z4971 u39 39) u103 103),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1950,Z5637,Z1950,Z1950⟩,⟨(R u113 Z2939 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,(R Z4435 u102 102),Z531,Z531⟩,⟨Z1369,Z5215,Z1369,Z1369⟩,⟨(R u44 Z2255 44),(R Z5754 u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3274,Z7056,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R (R Z7432 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u84 Z923 84),Z4705,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1554 29),Z5454,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),Z6102,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z180,Z3866,Z180,Z180⟩,⟨Z1116,Z4854,Z1116,Z1116⟩,⟨Z1815,(R Z5558 u102 102),Z1815,Z1815⟩,⟨Z2764,Z6414,Z2764,Z2764⟩⟩,⟨⟨Z380,Z4210,Z380,Z380⟩,⟨Z1242,Z4992,Z1242,Z1242⟩,⟨(R Z2082 u102 102),(R Z5668 u56 56),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z2989 126),Z6896,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z560,Z4486,Z560,Z560⟩,⟨Z1405,(R (R Z5239 u39 39) u103 103),Z1405,Z1405⟩,⟨(R u109 Z2319 109),(R (R (R (R Z5792 u39 39) u56 56) u102 102) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,Z7107,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R (R Z7456 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z980,Z4770,Z980,Z980⟩,⟨(R u93 Z1592 93),(R Z5475 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2576 49),(R (R Z6175 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3992,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1146,(R (R Z4882 u39 39) u103 103),Z1146,Z1146⟩,⟨(R u44 Z1832 44),(R (R Z5590 u39 39) u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2818,Z6518,Z2818,Z2818⟩⟩,⟨⟨(R u1 Z408 1),Z4327,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),(R (R Z5013 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2161,Z5692,Z2161,Z2161⟩,⟨Z3037,(R (R Z6936 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨(R Z586 u16 16),(R Z4539 u56 56),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u84 Z1441 84),Z5267,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2382,(R (R (R Z5824 u39 39) u56 56) u103 103),Z2382,Z2382⟩,⟨Z3430,Z7240,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R Z7596 u128 128),(R u1 Z100 1)⟩,⟨(R u84 Z1030 84),Z4806,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5499 u56 56),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2614 113),Z6258,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z314,Z4027,Z314,Z314⟩,⟨Z1180,Z4936,Z1180,Z1180⟩,⟨Z1863,(R Z5613 u56 56),Z1863,Z1863⟩,⟨Z2878,Z6666,Z2878,Z2878⟩⟩,⟨⟨Z488,Z4374,Z488,Z488⟩,⟨Z1341,Z5036,Z1341,Z1341⟩,⟨Z2209,(R (R Z5725 u39 39) u103 103),Z2209,Z2209⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6973,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (R Z4592 u39 39) u102 102) u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u124 Z1458 124),(R Z5294 u56 56),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z5970 u16 16) u80 80),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3489,Z7345,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R (R Z7418 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4648 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),Z5436,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),Z6054,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3820,(R Z7786 u128 128),(R Z162 u20 20)⟩,⟨(R u93 Z1082 93),(R Z4834 u56 56),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,Z5537,Z1762,Z1762⟩,⟨(R u49 Z2682 49),Z6350,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z357,Z4095,Z357,Z357⟩,⟨Z1230,(R Z4975 u56 56),Z1230,Z1230⟩,⟨Z2045,Z5646,Z2045,Z2045⟩,⟨(R Z2970 u60 60),Z6829,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z542,Z4442,Z542,Z542⟩,⟨Z1380,Z5223,Z1380,Z1380⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z5763 u39 39) u103 103),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3317,(R (R Z7070 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R (R Z7436 u16 16) u80 80),Z35⟩,⟨Z927,Z4736,Z927,Z927⟩,⟨(R u29 Z1564 29),Z5458,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),Z6118,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3881,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1120,(R (R Z4860 u39 39) u103 103),Z1120,Z1120⟩,⟨(R u44 Z1820 44),(R (R (R Z5562 u39 39) u56 56) u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u126 Z2775 126),Z6438,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z386,Z4227,Z386,Z386⟩,⟨(R u84 Z1246 84),Z4996,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u109 Z2110 109),(R Z5674 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3012,Z6906,Z3012,Z3012⟩⟩,⟨⟨Z564,Z4516,Z564,Z564⟩,⟨Z1409,Z5247,Z1409,Z1409⟩,⟨(R u109 Z2326 109),(R (R Z5798 u56 56) u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,Z7180,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R (R Z7463 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z1018 84),(R (R Z4776 u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1604,(R (R Z5481 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u49 Z2586 49),Z6190,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z270,Z4002,Z270,Z270⟩,⟨Z1152,Z4897,Z1152,Z1152⟩,⟨(R u44 Z1836 44),(R Z5594 u56 56),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2831,Z6554,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z446 65),Z4332,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1310,Z5020,Z1310,Z1310⟩,⟨Z2180,(R Z5698 u56 56),Z2180,Z2180⟩,⟨(R u124 Z3080 124),(R (R Z6941 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z605,(R Z4555 u102 102),Z605,Z605⟩,⟨(R u124 Z1446 124),(R Z5273 u56 56),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2394 45),(R (R (R Z5834 u39 39) u56 56) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3452,Z7259,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,Z7654,(R u1 Z104 1)⟩,⟨(R u84 Z1034 84),Z4813,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5514,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2626,(R (R Z6294 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z328,Z4047,Z328,Z328⟩,⟨Z1195,Z4955,Z1195,Z1195⟩,⟨(R Z1868 u108 108),(R Z5619 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2887 u128 128),(R (R Z6749 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z501,(R Z4386 u102 102),Z501,Z501⟩,⟨Z1352,(R Z5043 u56 56),Z1352,Z1352⟩,⟨(R Z2237 u108 108),(R (R Z5731 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),Z6992,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4607 u56 56) u102 102),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1474 29),Z5302,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z5990,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3496,(R (R Z7398 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R (R Z7423 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z901,(R Z4659 u56 56),Z901,Z901⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5443,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2517 113),Z6066,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3830,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1098,(R (R Z4841 u39 39) u103 103),Z1098,Z1098⟩,⟨(R Z1788 u39 39),Z5545,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2714 113),Z6366,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,(R Z4108 u56 56),Z365,Z365⟩,⟨(R u84 Z1234 84),Z4981,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2074,Z5657,Z2074,Z2074⟩,⟨(R u126 Z2978 126),(R Z6838 u128 128),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z546,Z4450,Z546,Z546⟩,⟨Z1386,Z5228,Z1386,Z1386⟩,⟨(R u45 Z2300 45),(R Z5770 u56 56),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3321,(R (R Z7076 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R (R Z7444 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z959 u20 20),Z4740,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1568 29),(R Z5464 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2551 113),Z6134,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z189,Z3886,Z189,Z189⟩,⟨Z1134,(R Z4869 u102 102),Z1134,Z1134⟩,⟨Z1824,(R Z5568 u56 56),Z1824,Z1824⟩,⟨Z2802,Z6462,Z2802,Z2802⟩⟩,⟨⟨Z395,(R Z4238 u56 56),Z395,Z395⟩,⟨(R u29 Z1255 29),Z5002,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),(R (R Z5680 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3028 124),(R Z6916 u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4522 u39 39) u103 103),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1414,Z5253,Z1414,Z1414⟩,⟨(R u45 Z2331 45),(R (R Z5807 u56 56) u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3382,(R (R Z7191 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3679,(R (R Z7481 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u84 Z1022 84),Z4783,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1629 u16 16),(R (R Z5487 u39 39) u103 103),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2590 49),Z6210,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4012,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1160,Z4924,Z1160,Z1160⟩,⟨Z1847,Z5601,Z1847,Z1847⟩,⟨(R Z2837 u103 103),Z6570,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z459,(R (R Z4340 u39 39) u103 103),Z459,Z459⟩,⟨Z1321,(R Z5024 u102 102),Z1321,Z1321⟩,⟨(R Z2185 u108 108),Z5710,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R (R Z6945 u16 16) u80 80) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4560 u39 39) u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u84 Z1450 84),(R Z5280 u102 102),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2411 109),(R Z5849 u56 56),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3458,(R (R Z7296 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7689,(R u65 Z118 65)⟩,⟨(R u84 Z1038 84),(R Z4817 u102 102),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5523 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6306 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z334,Z4070,Z334,Z334⟩,⟨Z1199,Z4960,Z1199,Z1199⟩,⟨Z1930,(R (R Z5625 u39 39) u103 103),Z1930,Z1930⟩,⟨(R Z2891 u128 128),(R Z6778 u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z509,Z4394,Z509,Z509⟩,⟨Z1356,(R Z5053 u56 56),Z1356,Z1356⟩,⟨Z2241,Z5737,Z2241,Z2241⟩,⟨Z3234,(R Z7000 u128 128),Z3234,Z3234⟩⟩,⟨⟨Z768,(R (R Z4624 u39 39) u103 103),Z768,Z768⟩,⟨(R u93 Z1485 93),Z5419,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2494 49),Z6014,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3505,(R (R Z7402 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R (R (R Z7410 u16 16) u80 80) u128 128),(R u1 Z4 1)⟩,⟨Z776,(R (R Z4631 u39 39) u103 103),Z776,Z776⟩,⟨(R u93 Z1491 93),Z5425,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),Z6034,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3793,(R Z7740 u128 128),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),(R Z4822 u56 56),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1735,(R Z5528 u56 56),Z1735,Z1735⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6326 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4086 u102 102),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1209,Z4967,Z1209,Z1209⟩,⟨Z1946,Z5632,Z1946,Z1946⟩,⟨(R u113 Z2927 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z519,Z4427,Z519,Z519⟩,⟨Z1362,Z5212,Z1362,Z1362⟩,⟨(R u44 Z2249 44),Z5746,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7038 u16 16) u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3582,(R (R Z7429 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u84 Z920 84),(R Z4679 u56 56),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5449,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2523 49),Z6090,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3855,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1111,(R Z4850 u102 102),Z1111,Z1111⟩,⟨(R Z1812 u103 103),(R Z5553 u102 102),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2744,(R Z6398 u128 128),Z2744,Z2744⟩⟩,⟨⟨(R Z377 u16 16),Z4202,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u84 Z1239 84),(R Z4987 u56 56),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z5664 u39 39) u103 103),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u124 Z2986 124),(R Z6882 u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z555,Z4470,Z555,Z555⟩,⟨Z1401,Z5236,Z1401,Z1401⟩,⟨(R u109 Z2315 109),(R (R (R Z5789 u39 39) u102 102) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,Z7082,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u1 Z44 1)⟩,⟨(R u84 Z971 84),(R Z4747 u56 56),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1583 93),Z5472,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2557 113),Z6162,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3975,Z247,Z247⟩,⟨Z1143,(R (R Z4877 u39 39) u103 103),Z1143,Z1143⟩,⟨(R u44 Z1829 44),(R Z5577 u56 56),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2812 u39 39) u56 56),Z6494,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R Z403 u80 80),Z4318,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1286 93),Z5007,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2151 44),Z5687,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3033 124),(R (R Z6933 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u44 Z580 44),Z4534,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5261,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2356 109),(R (R (R Z5819 u39 39) u56 56) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3399,(R (R Z7199 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u1 Z91 1)⟩,⟨(R u84 Z1027 84),Z4803,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1654 u128 128),Z5494,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2605 113),Z6242,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,(R (R Z4020 u39 39) u103 103),Z300,Z300⟩,⟨Z1171,Z4930,Z1171,Z1171⟩,⟨Z1856,Z5610,Z1856,Z1856⟩,⟨Z2870,Z6614,Z2870,Z2870⟩⟩,⟨⟨Z475,Z4366,Z475,Z475⟩,⟨Z1329,(R (R Z5031 u39 39) u103 103),Z1329,Z1329⟩,⟨(R u44 Z2197 44),(R Z5720 u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6966,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4587,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1455 124),(R (R Z5287 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2435,Z5954,Z2435,Z2435⟩,⟨Z3465,(R (R Z7304 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3540,(R (R Z7414 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4636 u39 39) u56 56) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5432,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2510 113),(R (R Z6043 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z146,Z3799,(R Z7767 u128 128),Z146⟩,⟨(R u93 Z1070 93),(R (R Z4830 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1759 u102 102),(R (R Z5534 u39 39) u103 103),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R Z6343 u16 16) u80 80),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z353,(R (R Z4091 u39 39) u103 103),Z353,Z353⟩,⟨(R (R Z1227 u20 20) u56 56),Z4972,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2030,Z5638,Z2030,Z2030⟩,⟨(R Z2942 u125 125),(R (R Z6791 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z536,(R (R Z4438 u39 39) u103 103),Z536,Z536⟩,⟨Z1370,Z5216,Z1370,Z1370⟩,⟨(R u44 Z2257 44),(R (R Z5757 u56 56) u102 102),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R (R Z3285 u56 56) u60 60) u62 62),(R Z7067 u128 128),(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R (R (R Z7433 u16 16) u80 80) u128 128),(R u65 Z31 65)⟩,⟨(R u84 Z924 84),Z4707,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1555 29),(R Z5455 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),Z6106,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3868,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1117,(R Z4855 u56 56),Z1117,Z1117⟩,⟨(R Z1817 u103 103),(R (R Z5559 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u126 Z2769 126),Z6418,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z382,Z4215,Z382,Z382⟩,⟨Z1243,(R Z4993 u102 102),Z1243,Z1243⟩,⟨Z2083,Z5671,Z2083,Z2083⟩,⟨(R u126 Z2990 126),(R (R Z6902 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z561,Z4487,Z561,Z561⟩,⟨Z1406,Z5240,Z1406,Z1406⟩,⟨(R u109 Z2321 109),(R (R (R Z5795 u39 39) u102 102) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,(R Z7136 u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R (R Z7459 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z988,Z4773,Z988,Z988⟩,⟨(R u93 Z1593 93),(R Z5476 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2577 49),Z6178,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z263,Z3994,Z263,Z263⟩,⟨Z1147,Z4884,Z1147,Z1147⟩,⟨(R u44 Z1833 44),Z5591,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2820,Z6534,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z434 65),Z4328,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,Z5014,Z1304,Z1304⟩,⟨Z2170,Z5693,Z2170,Z2170⟩,⟨Z3042,(R (R Z6937 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z593,Z4550,Z593,Z593⟩,⟨Z1442,(R Z5268 u102 102),Z1442,Z1442⟩,⟨(R u45 Z2383 45),(R (R Z5827 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3433,(R Z7247 u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,Z7643,(R u1 Z101 1)⟩,⟨(R u84 Z1031 84),Z4808,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5502,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2615 113),Z6262,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z317,(R Z4034 u56 56),Z317,Z317⟩,⟨Z1181,Z4952,Z1181,Z1181⟩,⟨(R Z1865 u108 108),Z5616,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2879,Z6714,Z2879,Z2879⟩⟩,⟨⟨Z489,Z4378,Z489,Z489⟩,⟨Z1347,Z5037,Z1347,Z1347⟩,⟨Z2233,(R (R Z5726 u39 39) u103 103),Z2233,Z2233⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z6974,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4594 u102 102),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5297,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5974,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3491,(R Z7361 u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R (R Z7419 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4651,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5438,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2514 113),Z6055,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z163,Z3822,(R Z7795 u128 128),Z163⟩,⟨(R u93 Z1083 93),Z4837,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1763 u102 102),(R Z5538 u56 56),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2693 49),Z6354,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z359,Z4099,Z359,Z359⟩,⟨Z1231,Z4978,Z1231,Z1231⟩,⟨Z2048,(R Z5654 u102 102),Z2048,Z2048⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6830,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z543,Z4443,Z543,Z543⟩,⟨Z1381,Z5224,Z1381,Z1381⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R (R Z5764 u39 39) u56 56) u103 103),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3318,(R (R Z7072 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R (R Z7438 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z934,Z4737,Z934,Z934⟩,⟨(R u29 Z1565 29),Z5459,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),Z6122,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z185,Z3882,Z185,Z185⟩,⟨Z1121,Z4862,Z1121,Z1121⟩,⟨Z1821,(R (R Z5565 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u126 Z2778 126),Z6442,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z389,Z4230,Z389,Z389⟩,⟨Z1247,Z4997,Z1247,Z1247⟩,⟨(R u109 Z2115 109),(R Z5675 u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3018,Z6907,Z3018,Z3018⟩⟩,⟨⟨Z565,(R Z4519 u102 102),Z565,Z565⟩,⟨Z1410,Z5248,Z1410,Z1410⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z5801 u102 102),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3359,(R (R Z7188 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R (R Z7466 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z1019 84),Z4777,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1606,(R (R Z5482 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2587 49),Z6194,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,Z4006,Z276,Z276⟩,⟨Z1154,(R Z4900 u56 56),Z1154,Z1154⟩,⟨Z1837,Z5598,Z1837,Z1837⟩,⟨(R Z2834 u103 103),Z6558,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4334 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1315,(R (R (R Z5021 u39 39) u102 102) u103 103),Z1315,Z1315⟩,⟨Z2182,Z5701,Z2182,Z2182⟩,⟨(R u124 Z3082 124),(R (R Z6942 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4556 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u84 Z1447 84),(R (R (R Z5277 u39 39) u102 102) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2395 45),(R Z5839 u56 56),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3454,(R (R Z7293 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R Z7659 u128 128),(R u65 Z115 65)⟩,⟨(R u84 Z1035 84),Z4814,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5515,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,(R (R Z6298 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z329,Z4054,Z329,Z329⟩,⟨Z1196,(R Z4957 u102 102),Z1196,Z1196⟩,⟨(R Z1869 u108 108),(R Z5620 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2888 u128 128),Z6756,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4388 u102 102),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1353,Z5046,Z1353,Z1353⟩,⟨(R Z2238 u108 108),Z5732,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z6993,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4618 u102 102),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1477 29),(R Z5303 u56 56),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z5994,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3498,(R (R Z7399 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R (R Z7424 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z904 u20 20),(R Z4660 u56 56),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1527 93),(R Z5445 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2518 113),Z6070,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3841,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1101,Z4842,Z1101,Z1101⟩,⟨Z1789,(R Z5547 u56 56),Z1789,Z1789⟩,⟨(R u113 Z2719 113),Z6378,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,Z4118,Z366,Z366⟩,⟨Z1235,(R Z4982 u102 102),Z1235,Z1235⟩,⟨Z2075,Z5658,Z2075,Z2075⟩,⟨(R u126 Z2979 126),(R Z6847 u128 128),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z547,(R Z4455 u56 56),Z547,Z547⟩,⟨Z1391,Z5229,Z1391,Z1391⟩,⟨(R u45 Z2304 45),Z5773,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3323,(R (R Z7077 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R (R Z7445 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z960 u20 20),Z4741,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1569 29),(R (R Z5465 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2553 113),Z6138,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3887,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1137,(R Z4871 u102 102),Z1137,Z1137⟩,⟨Z1825,Z5571,Z1825,Z1825⟩,⟨Z2805,Z6470,Z2805,Z2805⟩⟩,⟨⟨Z398,Z4250,Z398,Z398⟩,⟨(R u29 Z1260 29),(R Z5003 u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2133,(R (R Z5681 u39 39) u103 103),Z2133,Z2133⟩,⟨(R u124 Z3029 124),(R (R Z6917 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z573,(R (R Z4523 u39 39) u103 103),Z573,Z573⟩,⟨Z1416,(R Z5254 u56 56),Z1416,Z1416⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5810 u102 102),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3385,(R (R Z7192 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z87,Z3689,(R (R (R Z7482 u16 16) u80 80) u128 128),Z87⟩,⟨(R u84 Z1023 84),Z4799,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1630 u16 16),Z5488,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2591 49),Z6218,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4013 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1165,Z4925,Z1165,Z1165⟩,⟨Z1848,Z5602,Z1848,Z1848⟩,⟨(R Z2838 u103 103),Z6578,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u14 Z465 14),Z4342,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1322,(R (R Z5025 u56 56) u102 102),Z1322,Z1322⟩,⟨(R Z2186 u108 108),Z5712,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6950,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4562,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1451,(R (R Z5281 u56 56) u102 102),Z1451,Z1451⟩,⟨(R u109 Z2412 109),(R Z5853 u56 56),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3460,(R (R Z7297 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,Z7691,(R u65 Z125 65)⟩,⟨(R u84 Z1039 84),(R (R Z4818 u39 39) u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5524 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z6307 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z340,Z4071,Z340,Z340⟩,⟨Z1200,Z4961,Z1200,Z1200⟩,⟨Z1936,(R (R Z5626 u39 39) u103 103),Z1936,Z1936⟩,⟨(R Z2892 u128 128),(R (R Z6779 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z510 u78 78),Z4404,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1357,Z5208,Z1357,Z1357⟩,⟨(R u44 Z2243 44),Z5738,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3235,Z7004,Z3235,Z3235⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4626 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),Z5420,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2495 49),Z6018,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3506,(R (R Z7403 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R (R Z7411 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4632 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),Z5426,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),Z6035,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3794,Z7743,(R u65 Z130 65)⟩,⟨(R u29 Z1050 29),Z4825,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1736,Z5531,Z1736,Z1736⟩,⟨(R u124 Z2665 124),(R (R Z6330 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4087 u102 102),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1215,Z4968,Z1215,Z1215⟩,⟨Z1947,Z5633,Z1947,Z1947⟩,⟨(R u113 Z2928 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z522,(R Z4433 u102 102),Z522,Z522⟩,⟨Z1364,(R Z5213 u102 102),Z1364,Z1364⟩,⟨(R u44 Z2251 44),(R Z5749 u56 56),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7041,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R (R Z7430 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u84 Z921 84),Z4691,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5450 u56 56),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2524 49),Z6094,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z178,Z3857,Z178,Z178⟩,⟨Z1113,(R (R Z4851 u39 39) u103 103),Z1113,Z1113⟩,⟨(R Z1813 u103 103),(R Z5554 u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2753,Z6402,Z2753,Z2753⟩⟩,⟨⟨(R Z378 u16 16),Z4206,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u84 Z1240 84),Z4990,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R Z2080 u102 102) u103 103),Z5666,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u124 Z2987 124),(R (R Z6886 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z557,(R Z4478 u102 102),Z557,Z557⟩,⟨Z1402,Z5237,Z1402,Z1402⟩,⟨(R u109 Z2317 109),(R (R (R Z5790 u39 39) u102 102) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,Z7083,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R (R Z7453 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z972 84),Z4750,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1590 93),(R (R (R Z5473 u39 39) u102 102) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),Z6170,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3976,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1144,(R (R Z4878 u39 39) u103 103),Z1144,Z1144⟩,⟨Z1830,Z5580,Z1830,Z1830⟩,⟨Z2815,Z6498,Z2815,Z2815⟩⟩,⟨⟨(R Z404 u80 80),Z4322,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1287 93),(R Z5008 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2152 44),Z5688,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3034 124),(R (R Z6934 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u44 Z581 44),Z4535,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5263,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z5822 u39 39) u103 103),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3422,(R (R Z7200 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3726,(R Z7530 u128 128),(R u1 Z92 1)⟩,⟨(R u84 Z1028 84),(R Z4804 u102 102),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5495 u56 56),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2612 113),Z6246,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z306,Z4022,Z306,Z306⟩,⟨Z1172,Z4931,Z1172,Z1172⟩,⟨Z1857,Z5611,Z1857,Z1857⟩,⟨Z2872,Z6658,Z2872,Z2872⟩⟩,⟨⟨(R u14 Z476 14),Z4367,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1330,(R (R (R Z5032 u39 39) u56 56) u103 103),Z1330,Z1330⟩,⟨(R u44 Z2198 44),(R (R Z5721 u56 56) u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6970 u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R (R Z4590 u39 39) u102 102) u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u84 Z1456 84),(R (R (R Z5288 u39 39) u56 56) u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u44 Z2452 44),Z5958,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3467,(R (R Z7305 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R (R Z7415 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4646 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,(R Z5434 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2511 113),Z6046,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z148,Z3800,Z7771,Z148⟩,⟨(R u93 Z1076 93),Z4831,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1760 u102 102),Z5535,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u84 Z2673 84),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z354,(R (R Z4092 u39 39) u103 103),Z354,Z354⟩,⟨(R u84 Z1228 84),Z4973,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2041,Z5642,Z2041,Z2041⟩,⟨Z2946,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z539,(R (R Z4439 u39 39) u103 103),Z539,Z539⟩,⟨Z1374,Z5217,Z1374,Z1374⟩,⟨(R u44 Z2260 44),(R (R Z5761 u39 39) u103 103),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R Z7068 u16 16) u80 80),(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z3286 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R (R Z7434 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u84 Z925 84),(R Z4719 u56 56),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1556 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2529 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z182,Z3875,Z182,Z182⟩,⟨Z1118,Z4858,Z1118,Z1118⟩,⟨Z1818,(R (R Z5560 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u126 Z2771 126),Z6426,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z383,(R (R Z4222 u39 39) u103 103),Z383,Z383⟩,⟨(R u84 Z1244 84),(R (R Z4994 u39 39) u103 103),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u45 Z2084 45),(R (R (R Z5672 u39 39) u102 102) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 Z2991 126),Z6903,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z562,Z4491,Z562,Z562⟩,⟨Z1407,Z5242,Z1407,Z1407⟩,⟨(R u109 Z2322 109),(R Z5796 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3353,(R Z7144 u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u65 Z65 65)⟩,⟨(R u84 Z1016 84),Z4774,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1594 93),(R (R Z5477 u56 56) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2578 49),Z6182,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3996,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1148,(R Z4885 u56 56),Z1148,Z1148⟩,⟨Z1834,Z5592,Z1834,Z1834⟩,⟨Z2822,Z6538,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z440 65),Z4330,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,Z5015,Z1307,Z1307⟩,⟨Z2171,(R Z5694 u56 56),Z2171,Z2171⟩,⟨Z3044,(R (R Z6938 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z594,Z4551,Z594,Z594⟩,⟨(R u124 Z1443 124),(R (R Z5269 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2385 45),(R (R (R Z5828 u39 39) u56 56) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3434,Z7248,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,Z7646,(R u1 Z102 1)⟩,⟨(R u84 Z1032 84),(R Z4809 u56 56),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5505 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),Z6270,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z321,(R Z4035 u56 56),Z321,Z321⟩,⟨Z1184,Z4953,Z1184,Z1184⟩,⟨(R Z1866 u108 108),(R (R (R Z5617 u39 39) u102 102) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2882,(R (R Z6716 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z499,Z4382,Z499,Z499⟩,⟨Z1349,(R Z5038 u56 56),Z1349,Z1349⟩,⟨Z2235,(R (R Z5727 u39 39) u103 103),Z2235,Z2235⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z6976,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4595 u102 102),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1468 29),Z5298,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z5978,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3493,(R Z7369 u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R (R Z7421 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z883,Z4654,Z883,Z883⟩,⟨(R u29 Z1505 29),(R Z5439 u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),Z6058,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3823,Z7803,(R Z164 u20 20)⟩,⟨Z1095,Z4838,Z1095,Z1095⟩,⟨Z1765,Z5541,Z1765,Z1765⟩,⟨(R u113 Z2708 113),Z6358,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,Z4102,Z360,Z360⟩,⟨(R u84 Z1232 84),Z4979,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5655 u39 39) u103 103),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u124 Z2975 124),Z6831,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z544,Z4444,Z544,Z544⟩,⟨Z1382,Z5225,Z1382,Z1382⟩,⟨(R u45 Z2297 45),(R (R Z5767 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3319,(R (R Z7073 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R (R Z7442 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z936,Z4738,Z936,Z936⟩,⟨(R u29 Z1566 29),(R Z5460 u56 56),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2549 113),Z6126,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3883,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1128,(R Z4864 u56 56),Z1128,Z1128⟩,⟨Z1822,Z5566,Z1822,Z1822⟩,⟨(R Z2783 u102 102),Z6454,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z391,Z4231,Z391,Z391⟩,⟨Z1251,(R Z4998 u56 56),Z1251,Z1251⟩,⟨(R u109 Z2116 109),(R (R Z5676 u56 56) u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3023 u60 60),Z6908,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z567,(R Z4520 u102 102),Z567,Z567⟩,⟨Z1411,(R (R Z5250 u39 39) u103 103),Z1411,Z1411⟩,⟨Z2329,(R (R Z5803 u56 56) u102 102),Z2329,Z2329⟩,⟨Z3373,(R (R Z7189 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u65 Z69 65)⟩,⟨(R u84 Z1020 84),Z4779,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1624,(R (R Z5483 u39 39) u103 103),Z1624,Z1624⟩,⟨(R u49 Z2588 49),Z6198,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z285,Z4007,Z285,Z285⟩,⟨Z1155,Z4922,Z1155,Z1155⟩,⟨(R u44 Z1838 44),(R Z5599 u102 102),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2835,Z6562,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z452 65),(R Z4336 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1316,(R Z5022 u102 102),Z1316,Z1316⟩,⟨(R Z2183 u108 108),(R Z5704 u56 56),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3087 124),(R (R Z6943 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4558 u39 39) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5278 u102 102),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2398 45),Z5842,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3455,(R (R Z7294 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R Z7666 u128 128),(R u65 Z116 65)⟩,⟨(R u84 Z1036 84),Z4815,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5516,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z6302 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z331,Z4062,Z331,Z331⟩,⟨Z1197,(R (R Z4958 u39 39) u103 103),Z1197,Z1197⟩,⟨(R Z1870 u108 108),(R (R Z5621 u56 56) u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2889,(R (R Z6764 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4390 u39 39) u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1354,(R Z5047 u56 56),Z1354,Z1354⟩,⟨(R Z2239 u108 108),Z5733,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3216,Z6995,Z3216,Z3216⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4619 u102 102),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5306,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2490 49),Z5998,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,(R (R Z7400 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R (R Z7425 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z905 u20 20),Z4670,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1528 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),Z6078,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z172,Z3843,Z172,Z172⟩,⟨Z1102,Z4844,Z1102,Z1102⟩,⟨(R Z1791 u39 39),Z5550,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2720 113),Z6386,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z369,Z4119,Z369,Z369⟩,⟨Z1236,(R (R Z4983 u39 39) u103 103),Z1236,Z1236⟩,⟨Z2076,(R Z5659 u56 56),Z2076,Z2076⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z6855 u128 128),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z548,Z4466,Z548,Z548⟩,⟨Z1394,Z5230,Z1394,Z1394⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5774,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3324,(R (R Z7078 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R (R Z7447 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z967 84),(R Z4742 u102 102),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1580 93),Z5466,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2554 113),Z6146,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3888,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1139,(R (R Z4872 u56 56) u102 102),Z1139,Z1139⟩,⟨(R u44 Z1826 44),Z5572,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2809 u56 56),Z6478,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z400 u80 80),Z4251,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1261 29),(R (R Z5004 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2136,(R (R Z5682 u39 39) u103 103),Z2136,Z2136⟩,⟨(R u124 Z3030 124),Z6920,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4524 u39 39) u103 103),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1419,Z5258,Z1419,Z1419⟩,⟨(R u45 Z2334 45),(R (R Z5813 u56 56) u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3390,(R (R Z7193 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R (R Z7484 u16 16) u80 80),Z88⟩,⟨(R u84 Z1024 84),Z4800,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1631 u16 16),Z5489,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2602 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4016 u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1167,Z4926,Z1167,Z1167⟩,⟨Z1850,Z5603,Z1850,Z1850⟩,⟨(R Z2839 u103 103),Z6586,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u14 Z466 14),Z4343,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1325,(R Z5028 u102 102),Z1325,Z1325⟩,⟨Z2187,(R Z5713 u56 56),Z2187,Z2187⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6954,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4563,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u124 Z1452 124),(R Z5284 u102 102),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2420 109),Z5856,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3462,(R (R Z7298 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R Z7696 u128 128),(R u65 Z126 65)⟩,⟨(R u84 Z1040 84),Z4819,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1712,Z5525,Z1712,Z1712⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z6310 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z343,Z4072,Z343,Z343⟩,⟨Z1201,(R Z4962 u56 56),Z1201,Z1201⟩,⟨Z1937,(R (R Z5627 u39 39) u103 103),Z1937,Z1937⟩,⟨(R u49 Z2895 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4406 u56 56),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1358,Z5209,Z1358,Z1358⟩,⟨(R u44 Z2244 44),(R Z5739 u56 56),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3237,(R Z7008 u128 128),Z3237,Z3237⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4627 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5422 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2496 49),Z6022,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3519,(R (R Z7405 u16 16) u80 80),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3536,(R (R Z7412 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4634 u39 39) u56 56) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5427 u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),Z6038,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z139,Z3795,(R Z7747 u128 128),Z139⟩,⟨(R u29 Z1051 29),Z4827,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1752,Z5532,Z1752,Z1752⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6334 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4088 u102 102),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z4970 u102 102),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1949,(R Z5634 u56 56),Z1949,Z1949⟩,⟨(R u113 Z2934 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z524,(R Z4434 u102 102),Z524,Z524⟩,⟨Z1368,(R (R Z5214 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u44 Z2253 44),(R (R (R Z5753 u39 39) u102 102) u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3263 u125 125),(R (R Z7053 u16 16) u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R (R Z7431 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u84 Z922 84),(R Z4696 u56 56),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1553,Z5453,Z1553,Z1553⟩,⟨(R u49 Z2525 49),(R Z6098 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3861,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1114,Z4852,Z1114,Z1114⟩,⟨(R Z1814 u103 103),(R (R Z5555 u56 56) u102 102),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u126 Z2762 126),Z6410,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z379 u16 16),Z4207,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1241,Z4991,Z1241,Z1241⟩,⟨(R Z2081 u103 103),Z5667,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u124 Z2988 124),Z6892,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z559,(R (R Z4482 u39 39) u103 103),Z559,Z559⟩,⟨Z1404,(R Z5238 u102 102),Z1404,Z1404⟩,⟨(R u109 Z2318 109),(R (R (R Z5791 u39 39) u102 102) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,Z7095,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R (R Z7455 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z979,Z4769,Z979,Z979⟩,⟨(R u93 Z1591 93),(R Z5474 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,(R (R Z6174 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u14 Z261 14),Z3990,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1145,(R (R (R Z4879 u39 39) u56 56) u103 103),Z1145,Z1145⟩,⟨Z1831,(R Z5583 u56 56),Z1831,Z1831⟩,⟨Z2817,Z6502,Z2817,Z2817⟩⟩,⟨⟨(R Z405 u80 80),Z4326,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1292 93),Z5011,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,(R Z5689 u56 56),Z2156,Z2156⟩,⟨(R u124 Z3035 124),(R (R Z6935 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4538 u56 56),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1440,(R Z5264 u56 56),Z1440,Z1440⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z5823 u39 39) u103 103),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3427,(R (R (R Z7201 u16 16) u80 80) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3729,(R Z7538 u128 128),(R u1 Z99 1)⟩,⟨(R u84 Z1029 84),(R (R Z4805 u39 39) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5498,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2613 113),Z6254,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z308,Z4023,Z308,Z308⟩,⟨Z1173,(R Z4933 u56 56),Z1173,Z1173⟩,⟨Z1860,Z5612,Z1860,Z1860⟩,⟨Z2876,Z6662,Z2876,Z2876⟩⟩,⟨⟨(R u14 Z478 14),Z4370,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1332,(R (R Z5035 u39 39) u103 103),Z1332,Z1332⟩,⟨(R u44 Z2199 44),(R Z5724 u102 102),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6971,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R (R Z4591 u39 39) u102 102) u103 103),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5291 u39 39) u103 103),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R Z2459 u16 16),Z5962,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3488,(R Z7342 u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3546,(R (R Z7417 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4647 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),Z6050,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z159,Z3818,(R Z7775 u128 128),Z159⟩,⟨(R u93 Z1077 93),Z4833,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1761 u102 102),Z5536,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z356,Z4094,Z356,Z356⟩,⟨Z1229,Z4974,Z1229,Z1229⟩,⟨Z2043,(R Z5643 u56 56),Z2043,Z2043⟩,⟨Z2956,(R Z6805 u128 128),Z2956,Z2956⟩⟩,⟨⟨Z541,Z4441,Z541,Z541⟩,⟨Z1376,(R Z5218 u56 56),Z1376,Z1376⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z5762 u39 39) u103 103),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R Z7069 u16 16) u80 80),(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R (R Z7435 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z926,Z4734,Z926,Z926⟩,⟨(R u29 Z1557 29),Z5457,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2530 49),Z6114,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3880,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1119,(R Z4859 u102 102),Z1119,Z1119⟩,⟨Z1819,(R (R Z5561 u39 39) u103 103),Z1819,Z1819⟩,⟨Z2773,Z6434,Z2773,Z2773⟩⟩,⟨⟨Z385,(R (R Z4223 u39 39) u103 103),Z385,Z385⟩,⟨(R u84 Z1245 84),Z4995,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u45 Z2089 45),(R Z5673 u102 102),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2999,Z6905,Z2999,Z2999⟩⟩,⟨⟨Z563,Z4510,Z563,Z563⟩,⟨Z1408,(R Z5243 u56 56),Z1408,Z1408⟩,⟨(R u109 Z2324 109),(R Z5797 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3355,(R (R Z7173 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R (R Z7462 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),(R Z4775 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1595 93),(R Z5480 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2579 49),Z6186,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3999,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1149,Z4888,Z1149,Z1149⟩,⟨(R u44 Z1835 44),Z5593,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2828,Z6546,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z441 65),Z4331,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1309,(R Z5017 u56 56),Z1309,Z1309⟩,⟨Z2179,Z5697,Z2179,Z2179⟩,⟨Z3051,(R (R Z6940 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z599,(R Z4553 u102 102),Z599,Z599⟩,⟨Z1445,Z5271,Z1445,Z1445⟩,⟨(R u45 Z2386 45),(R (R Z5831 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3451,Z7251,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,(R Z7651 u128 128),(R u1 Z103 1)⟩,⟨(R u84 Z1033 84),Z4812,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5513 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),Z6282,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4046,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1193,Z4954,Z1193,Z1193⟩,⟨Z1867,(R Z5618 u102 102),Z1867,Z1867⟩,⟨Z2885,(R (R Z6733 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z500,Z4384,Z500,Z500⟩,⟨Z1350,Z5041,Z1350,Z1350⟩,⟨(R Z2236 u108 108),(R (R (R Z5728 u39 39) u56 56) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z6977,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨Z724,(R (R Z4606 u56 56) u102 102),Z724,Z724⟩,⟨(R u29 Z1470 29),(R Z5299 u56 56),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z5986,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3495,(R Z7376 u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R (R (R Z7422 u16 16) u80 80) u128 128),(R u65 Z21 65)⟩,⟨Z900,(R Z4657 u56 56),Z900,Z900⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5442,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2516 113),Z6062,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3825,(R Z7816 u128 128),(R Z165 u20 20)⟩,⟨Z1096,(R Z4840 u102 102),Z1096,Z1096⟩,⟨(R Z1786 u39 39),(R Z5542 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2713 113),Z6362,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z363,(R Z4107 u56 56),Z363,Z363⟩,⟨(R u84 Z1233 84),Z4980,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2073,Z5656,Z2073,Z2073⟩,⟨(R u124 Z2976 124),Z6833,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z545,Z4447,Z545,Z545⟩,⟨Z1383,(R (R Z5227 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u45 Z2299 45),Z5768,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,(R (R Z7074 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R (R (R Z7443 u16 16) u80 80) u128 128),(R u1 Z38 1)⟩,⟨(R Z957 u20 20),Z4739,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1567 29),Z5463,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),Z6130,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3885,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1133,(R (R (R Z4868 u39 39) u102 102) u103 103),Z1133,Z1133⟩,⟨(R u44 Z1823 44),Z5567,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2787,Z6458,Z2787,Z2787⟩⟩,⟨⟨Z392,Z4234,Z392,Z392⟩,⟨Z1254,Z5001,Z1254,Z1254⟩,⟨(R u109 Z2121 109),(R Z5679 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3026 124),Z6911,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z568,(R (R Z4521 u39 39) u103 103),Z568,Z568⟩,⟨Z1413,Z5251,Z1413,Z1413⟩,⟨(R u45 Z2330 45),(R Z5806 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3375,(R (R Z7190 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R (R Z7477 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z1021 84),(R Z4780 u56 56),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1627 u16 16),(R (R (R Z5484 u39 39) u56 56) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2589 49),Z6202,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4008,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1158,Z4923,Z1158,Z1158⟩,⟨Z1845,(R (R Z5600 u39 39) u103 103),Z1845,Z1845⟩,⟨(R Z2836 u103 103),(R Z6566 u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z455,(R (R Z4338 u39 39) u103 103),Z455,Z455⟩,⟨Z1318,(R Z5023 u102 102),Z1318,Z1318⟩,⟨(R Z2184 u108 108),(R (R Z5709 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3093 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4559 u39 39) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1449 124),(R Z5279 u102 102),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2409 109),Z5846,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,(R (R Z7295 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,Z7688,(R u65 Z117 65)⟩,⟨(R u84 Z1037 84),Z4816,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5521,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6303 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z332,Z4066,Z332,Z332⟩,⟨Z1198,Z4959,Z1198,Z1198⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5624 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z2890 u128 128),Z6771,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4392 u39 39) u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1355,Z5050,Z1355,Z1355⟩,⟨(R Z2240 u108 108),(R Z5734 u56 56),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3232,Z6996,Z3232,Z3232⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4623 u39 39) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1484 93),(R Z5309 u56 56),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2491 49),Z6006,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3501,(R (R Z7401 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R (R Z7426 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z906 u20 20),Z4671,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5447,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2521 113),Z6079,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3847,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1107,(R Z4845 u56 56),Z1107,Z1107⟩,⟨Z1799,(R (R (R Z5551 u39 39) u102 102) u103 103),Z1799,Z1799⟩,⟨(R Z2731 u125 125),Z6390,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z372,Z4120,Z372,Z372⟩,⟨Z1237,Z4985,Z1237,Z1237⟩,⟨(R (R Z2077 u102 102) u103 103),Z5662,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z6862 u128 128),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z550,Z4467,Z550,Z550⟩,⟨Z1395,(R Z5231 u56 56),Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z5778,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3325,(R (R Z7080 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R (R Z7450 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u84 Z968 84),(R (R Z4743 u39 39) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1581 93),Z5467,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),Z6154,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3889,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,(R Z4875 u102 102),Z1140,Z1140⟩,⟨(R u44 Z1827 44),(R Z5573 u56 56),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6482,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4314,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1267 29),Z5005,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 Z2138 44),(R (R (R Z5683 u39 39) u56 56) u103 103),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3031 124),(R Z6931 u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u44 Z575 44),Z4527,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1425,(R Z5259 u102 102),Z1425,Z1425⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5817 u39 39) u103 103),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3393,(R (R Z7194 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R (R Z7486 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u84 Z1025 84),Z4801,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1632 u16 16),(R Z5490 u56 56),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2603 113),(R (R Z6235 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4018 u39 39) u103 103),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1169,(R Z4928 u102 102),Z1169,Z1169⟩,⟨Z1851,(R Z5608 u102 102),Z1851,Z1851⟩,⟨Z2867,Z6594,Z2867,Z2867⟩⟩,⟨⟨(R u14 Z471 14),Z4350,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1327,(R (R Z5029 u39 39) u103 103),Z1327,Z1327⟩,⟨(R Z2188 u108 108),(R (R (R Z5717 u39 39) u102 102) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6959,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4567,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1453 84),(R (R Z5285 u39 39) u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2421 109),(R Z5859 u56 56),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3463,(R (R Z7299 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,Z7697,(R u65 Z127 65)⟩,⟨(R u84 Z1041 84),Z4820,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1723,Z5526,Z1723,Z1723⟩,⟨(R u124 Z2659 124),(R (R Z6314 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z347,Z4079,Z347,Z347⟩,⟨Z1203,Z4965,Z1203,Z1203⟩,⟨Z1943,(R (R (R Z5628 u39 39) u56 56) u103 103),Z1943,Z1943⟩,⟨Z2916,(R (R Z6782 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z512,Z4418,Z512,Z512⟩,⟨Z1359,Z5210,Z1359,Z1359⟩,⟨(R u44 Z2246 44),Z5742,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7011,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4628 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2497 49),(R Z6026 u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3527,(R (R Z7406 u16 16) u80 80),Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33742 ok33742)
