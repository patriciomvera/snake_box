import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s35078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389533793) (lf 7969885227341442498568) (lf 57349)) (node (lf 1466531) (lf 1080950779504255006) (lf 9076897053841562697766) (lf 1466531)) (node (lf 1630279) (lf 8265096193911231774748) (lf 1630279) (lf 1630279)) (node (lf 9224371956932425629850) (lf 8265096220299510841420) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 4899020807) (lf 3522863) (lf 101164599672846) (lf 4899020807)) (node (lf 11142112669538808283150) (lf 12886237248) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679437) (lf 9298239963929923944478) (lf 1679437) (lf 1679437)) (node (lf 1990887) (lf 1130494775062216712) (lf 1990887) (lf 1990887))) (node (node (lf 10134659219) (lf 3359067) (lf 8707836061681529323540) (lf 10134659219)) (node (lf 65424633159703) (lf 1135024762163740739) (lf 65424633159703) (lf 65424633159703)) (node (lf 132506252353737) (lf 864786794422992942) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449976939) (lf 1130534358420930582) (lf 7449976939) (lf 7449976939))) (node (node (lf 48929945346057) (lf 107212584894488) (lf 129755526299716) (lf 48929945346057)) (node (lf 4362575901) (lf 7896125281440327368728) (lf 4362575901) (lf 4362575901)) (node (lf 119311441649815) (lf 1008906378532208694) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177937) (lf 1130531063107223622) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1335435) (lf 3211529) (lf 8707908112678497615880) (lf 1335435)) (node (lf 12282355879) (lf 1008900880973979692) (lf 9076897063737167347768) (lf 12282355879)) (node (lf 57729796874311) (lf 7527046288075924013086) (lf 57729796874311) (lf 57729796874311)) (node (lf 14832804045) (lf 1008922871206674510) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624270987) (lf 3506491) (lf 9002749776382260445198) (lf 13624270987)) (node (lf 1974445) (lf 13423108168) (lf 1974445) (lf 1974445)) (node (lf 114912724082829) (lf 7822284272944942678060) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852564549) (lf 10403020812) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339626131) (lf 3178857) (lf 7231862349700968775702) (lf 99516339626131)) (node (lf 31339772813337) (lf 16913031292) (lf 31339772813337) (lf 31339772813337)) (node (lf 48933972369429) (lf 8855446057362144362542) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104396091627) (lf 16845946950) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 119309428007061) (lf 810737553593761820) (lf 127557845188696) (lf 119309428007061)) (node (lf 16980091037) (lf 1134990677437808664) (lf 16980091037) (lf 16980091037)) (node (lf 53332287348821) (lf 12214845494) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724904574675183108148) (lf 1130538761970434152) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 90169349013516) (lf 10000343173)) (node (lf 1908873) (lf 95668451393582) (lf 7969930297422576746566) (lf 1908873)) (node (lf 114912455614661) (lf 8264961087021922041886) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523603999) (lf 8855401042256591503444) (lf 8523603999) (lf 8523603999))) (node (node (lf 918828891447050372) (lf 3260743) (lf 8781541969884674048014) (lf 918828891447050372)) (node (lf 31339638579221) (lf 13690830915) (lf 31339638579221) (lf 31339638579221)) (node (lf 61028331806791) (lf 1080958476085739564) (lf 61028331806791) (lf 61028331806791)) (node (lf 7047274567) (lf 1130512367651176462) (lf 7047274567) (lf 7047274567))) (node (node (lf 1237015) (lf 3342709) (lf 107763145932836) (lf 1237015)) (node (lf 864792845495992472) (lf 7895918115857467949080) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 134704470319253) (lf 109963242962996) (lf 134704470319253) (lf 134704470319253)) (node (lf 1957999) (lf 16846340214) (lf 1957999) (lf 1957999))) (node (node (lf 1286173) (lf 954870333855924252) (lf 7305658340891777351716) (lf 1286173)) (node (lf 12819292319) (lf 95667980976156) (lf 12819292319) (lf 12819292319)) (node (lf 123709622509721) (lf 105561572622400) (lf 123709622509721) (lf 123709622509721)) (node (lf 135805995245751) (lf 81372987424776) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2617434119) (lf 3326245) (lf 9076770938758344933388) (lf 2617434119)) (node (lf 11068532865973856059428) (lf 12214362166) (lf 8707908152260916215888) (lf 11068532865973856059428)) (node (lf 128107668971721) (lf 963857187447881758) (lf 128107668971721) (lf 128107668971721)) (node (lf 123709958062288) (lf 1080987064327864416) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 95668115988618) (lf 3539279) (lf 91269397528596) (lf 95668115988618)) (node (lf 134702859460757) (lf 138546787237955) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436465229) (lf 11543756844) (lf 5436465229) (lf 5436465229)) (node (lf 16577781927) (lf 1130517865612050452) (lf 16577781927) (lf 16577781927))) (node (node (lf 118207768879239) (lf 3506559) (lf 130853024677926) (lf 118207768879239)) (node (lf 1548443) (lf 783709906502271000) (lf 1548443) (lf 1548443)) (node (lf 65426915254343) (lf 1008905281033994292) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946281) (lf 1130522266074546232) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960965571011592206) (lf 810737553727979550) (lf 8560181053094384680996) (lf 10551960965571011592206)) (node (lf 1613893) (lf 864776898818342940) (lf 1613893) (lf 1613893)) (node (lf 680011) (lf 963880277192065096) (lf 680011) (lf 680011)) (node (lf 8389566573) (lf 134149546344456) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 9002902895471056437256) (lf 548871)) (node (lf 10773348927598900822020) (lf 1134993975838007326) (lf 8560172056890246201400) (lf 10773348927598900822020)) (node (lf 118210990497927) (lf 117658213859356) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389402717) (lf 117661435084876) (lf 8389402717) (lf 8389402717))) (node (node (lf 110511187370119) (lf 3473717) (lf 118756785979406) (lf 110511187370119)) (node (lf 11745452175) (lf 1135012667535679552) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162629) (lf 7895990184446622285868) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925315) (lf 1130517864806744072) (lf 1925315) (lf 1925315))) (node (node (lf 14161207443) (lf 3490139) (lf 101165136543766) (lf 14161207443)) (node (lf 135802505339063) (lf 15033983072) (lf 135802505339063) (lf 135802505339063)) (node (lf 131956429430984) (lf 918829989951537198) (lf 131956429430984) (lf 131956429430984)) (node (lf 9224444023324234301610) (lf 16845668388) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 48932092846101) (lf 10201096216) (lf 118760544075846) (lf 48932092846101)) (node (lf 4094009373) (lf 1080947480969461784) (lf 4094009373) (lf 4094009373)) (node (lf 135804116164759) (lf 116560447045686) (lf 135804116164759) (lf 135804116164759)) (node (lf 111830139851395719213236274) (lf 1130538759688732742) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 8781713103371979554824) (lf 7158066364012550996100)) (node (lf 1368229) (lf 13087637548) (lf 8707755023276515573828) (lf 1368229)) (node (lf 57729259986953) (lf 9297933719155262193694) (lf 57729259986953) (lf 57729259986953)) (node (lf 14832738461) (lf 1080981565829988430) (lf 14832738461) (lf 14832738461))) (node (node (lf 3020136461) (lf 3408193) (lf 7674674275065304383502) (lf 3020136461)) (node (lf 1466419) (lf 1135017065582231619) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 9298023798844391161900) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443580645) (lf 1130504670935449612) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108525703317) (lf 3342697) (lf 7305658333195195957270) (lf 117108525703317)) (node (lf 1405158271937331224) (lf 138549404876924) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 64327135043605) (lf 131953073193006) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104396091621) (lf 16846094424) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 972878684850667668) (lf 864776894858919964) (lf 135254426697816) (lf 972878684850667668)) (node (lf 4362592287) (lf 8264852999531353325596) (lf 4362592287) (lf 4362592287)) (node (lf 48934106505241) (lf 7822338327135587500096) (lf 48934106505241) (lf 48934106505241)) (node (lf 1135041812513980628) (lf 1130538762373087342) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 108861046964236) (lf 13221601413)) (node (lf 3154485291) (lf 900818886352986164) (lf 9002947965552190685254) (lf 3154485291)) (node (lf 119311039013063) (lf 7527136360068471586846) (lf 119311039013063) (lf 119311039013063)) (node (lf 1843297) (lf 9298239993616737894484) (lf 1843297) (lf 1843297))) (node (node (lf 1171471) (lf 3408201) (lf 9076734911060837531662) (lf 1171471)) (node (lf 31339638464533) (lf 112158642372675) (lf 31339638464533) (lf 31339638464533)) (node (lf 43435743043599) (lf 116559775957036) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927719) (lf 1071934784021946382) (lf 7449927719) (lf 7449927719))) (node (node (lf 47832447049751) (lf 3342711) (lf 127554355527716) (lf 47832447049751)) (node (lf 499739) (lf 7084324427007554584600) (lf 499739) (lf 499739)) (node (lf 134704738771141) (lf 9298077846437966217268) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826438324271) (lf 1130511269750145062) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10478164998020038606860) (lf 1080953531236483100) (lf 7969822192339821985828) (lf 10478164998020038606860)) (node (lf 1441187619047702584) (lf 8264952078723155656732) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 119311307448473) (lf 117660629778496) (lf 119311307448473) (lf 119311307448473)) (node (lf 135805928128694) (lf 7305586267904576503816) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 81373390077966) (lf 10134560903)) (node (lf 11611234445) (lf 918839888039215168) (lf 9003074071839315427408) (lf 11611234445)) (node (lf 8560262142083443769540) (lf 1134993975838097438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 827459) (lf 138554572243056) (lf 827459) (lf 827459))) (node (node (lf 5435940877) (lf 3424597) (lf 114359142055956) (lf 5435940877)) (node (lf 9002857885867424759956) (lf 13087260750) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223439) (lf 98967723868206) (lf 6510223439) (lf 6510223439)) (node (lf 13282160193960349040712) (lf 1130534358286712852) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 118209782210711) (lf 878287699444989976) (lf 108863999754296) (lf 118209782210711)) (node (lf 1564827) (lf 7896026202248525037592) (lf 1564827) (lf 1564827)) (node (lf 65426780905495) (lf 12080627764) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856913489) (lf 1130537659237564472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 122606218043535) (lf 864777994370547742) (lf 8781713118765142343716) (lf 122606218043535)) (node (lf 97926681079912863791333380) (lf 918820091125661724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810635) (lf 109959619133512) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703804) (lf 7674593206973476683784) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 8707800026287440527368) (lf 1204357)) (node (lf 15369412773) (lf 107212987940894) (lf 9076689898154307928120) (lf 15369412773)) (node (lf 8486466154191170060422) (lf 1008892086894460956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6241820701) (lf 9298167931624653324364) (lf 6241820701) (lf 6241820701))) (node (node (lf 13490004101) (lf 3408183) (lf 134149948997646) (lf 13490004101)) (node (lf 8781505959233624260750) (lf 107215269642304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 8264952087519248678956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8929278100447367282850) (lf 1130534357481406472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29139004497941) (lf 3408225) (lf 118757322850326) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 123153758814275) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430150867) (lf 11677581358) (lf 14430150867) (lf 14430150867)) (node (lf 68727060930605) (lf 12349038648) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10330573028832560988168) (lf 83571339976728) (lf 134153707094086) (lf 10330573028832560988168)) (node (lf 12953559213) (lf 116558433779736) (lf 12953559213) (lf 12953559213)) (node (lf 135804116066455) (lf 9298122883533751631926) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 1130538760359821392) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483101701) (lf 3522833) (lf 8781289767206029213708) (lf 2483101701)) (node (lf 1368201) (lf 864786796906020910) (lf 8707800059272789360708) (lf 1368201)) (node (lf 57730333745221) (lf 7895990176750040891422) (lf 57730333745221) (lf 57730333745221)) (node (lf 6510338127) (lf 1135030259721961550) (lf 6510338127) (lf 6510338127))) (node (node (lf 95118293049483) (lf 3547567) (lf 7674728318260832927758) (lf 95118293049483)) (node (lf 12282405043) (lf 112163272900684) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 918828887218683948) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676933) (lf 1130533258238197772) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108525670533) (lf 3482023) (lf 7674728322658879438870) (lf 117108525670533)) (node (lf 101717107974297) (lf 7084252369413516525592) (lf 101717107974297) (lf 101717107974297)) (node (lf 102762974708232082422267924) (lf 8264961099116549947444) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104127590605) (lf 16846258284) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 237595) (lf 918823944650850332) (lf 130857722298476) (lf 237595)) (node (lf 8523341879) (lf 7895981168451274506268) (lf 8523341879) (lf 8523341879)) (node (lf 53332287234073) (lf 9298077853035035983936) (lf 53332287234073) (lf 53332287234073)) (node (lf 9298262528114529304756) (lf 7305541231908302716936) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1105927) (lf 3473695) (lf 129751768203276) (lf 1105927)) (node (lf 11745452171) (lf 1080962874132160564) (lf 9076770970644182138950) (lf 11745452171)) (node (lf 119310502125705) (lf 105563719991326) (lf 119310502125705) (lf 119310502125705)) (node (lf 6510288977) (lf 1135023662786642004) (lf 6510288977) (lf 6510288977))) (node (node (lf 5301985295) (lf 3440973) (lf 9076770939857856561166) (lf 5301985295)) (node (lf 64324987297813) (lf 117660831105102) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364581849158054887438) (lf 963864886713696300) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040927463) (lf 1130538755930636302) (lf 16040927463) (lf 16040927463))) (node (node (lf 84023517546408279848181766) (lf 3391869) (lf 135250937036836) (lf 84023517546408279848181766)) (node (lf 1007679) (lf 8855211858086892765208) (lf 1007679) (lf 1007679)) (node (lf 121510330671253) (lf 12080234548) (lf 121510330671253) (lf 121510330671253)) (node (lf 110621361578709332567834670) (lf 1130531060959739942) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 846763051944411276) (lf 13087506460) (lf 9002839860469435924516) (lf 846763051944411276)) (node (lf 565315) (lf 8264961085922410414108) (lf 565315) (lf 565315)) (node (lf 977398781112287384) (lf 9298167925027583557696) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2056315) (lf 101164197019656) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208351879) (lf 3440941) (lf 6789077437138304417806) (lf 11208351879)) (node (lf 15906218149) (lf 105558351306816) (lf 9076897081329353392216) (lf 15906218149)) (node (lf 8560262142083443769480) (lf 8855401012569777553438) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 942147) (lf 137997836312584) (lf 942147) (lf 942147))) (node (node (lf 1225023080049508360) (lf 3359063) (lf 130851816718356) (lf 1225023080049508360)) (node (lf 1499191) (lf 14227767363) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 100067235512366) (lf 6510223437) (lf 6510223437)) (node (lf 1621357445551800392) (lf 16845553686) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 7896026202252887867526) (lf 810731500307120152) (lf 129754720993336) (lf 7896026202252887867526)) (node (lf 2056371) (lf 8855301930079440338968) (lf 2056371) (lf 2056371)) (node (lf 103367511405016791359471638) (lf 8265006136212335362102) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584161873) (lf 1130522266879852612) (lf 7584161873) (lf 7584161873))) (node (node (lf 999903581552459918) (lf 918821190502998046) (lf 7674737338654227218470) (lf 999903581552459918)) (node (lf 117111478853765) (lf 8855355975473992138780) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827019) (lf 131954818023496) (lf 1827019) (lf 1827019)) (node (lf 8523800687) (lf 8560117987306438590472) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 8560262102494514708488) (lf 1204359)) (node (lf 10847144912193109418018) (lf 918828892922937388) (lf 8781587028970692018232) (lf 10847144912193109418018)) (node (lf 48933166964805) (lf 138548935098396) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101305045) (lf 1080976069211586636) (lf 15101305045) (lf 15101305045))) (node (node (lf 9597722763) (lf 3277113) (lf 7231862345302922264590) (lf 9597722763)) (node (lf 1581231) (lf 109964249645128) (lf 1581231) (lf 1581231)) (node (lf 100344827939107644646129676) (lf 8264961094718503436332) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7047258181) (lf 1130481581190922252) (lf 7047258181) (lf 7047258181))) (node (node (lf 83418980840614172431630340) (lf 3162467) (lf 134150485868566) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 1135039060579942512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134419) (lf 116559910174766) (lf 14430134419) (lf 14430134419)) (node (lf 68726792233005) (lf 13154345028) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 119307280507029) (lf 774708756574732316) (lf 129756331606096) (lf 119307280507029)) (node (lf 12685058205) (lf 9298239960631389061144) (lf 12685058205) (lf 12685058205)) (node (lf 9076770979996205891734) (lf 1008906380545622070) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 64329148440629) (lf 1130537661385048152) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 2483200005) (lf 3277079) (lf 7231799293808627335180) (lf 2483200005)) (node (lf 1351817) (lf 963865983540813870) (lf 8560262135479863541828) (lf 1351817)) (node (lf 48933703852041) (lf 9297942726354516951070) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523604055) (lf 131949851967566) (lf 8523604055) (lf 8523604055))) (node (node (lf 112710479093893) (lf 3342661) (lf 8781532962685419290638) (lf 112710479093893)) (node (lf 16308953267) (lf 963882476215304259) (lf 16308953267) (lf 16308953267)) (node (lf 8707800064226900869260) (lf 112161729380396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15369543845) (lf 1130484879860072462) (lf 15369543845) (lf 15369543845))) (node (node (lf 7822230220957885309074) (lf 3195253) (lf 8707908120375079010326) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 6420178589958019465240) (lf 12953526453) (lf 12953526453)) (node (lf 134704738771155) (lf 8855301945472603127860) (lf 134704738771155) (lf 134704738771155)) (node (lf 8855504637150434525356) (lf 16846323828) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1286299) (lf 85767142006812) (lf 135255903092846) (lf 1286299)) (node (lf 12953575607) (lf 774704906270769180) (lf 12953575607) (lf 12953575607)) (node (lf 123709622509781) (lf 1008911876090347584) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975260727) (lf 8707493781512778776584) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 7969885229540465754124) (lf 4764803079)) (node (lf 59926403964965) (lf 98966986276916) (lf 9076897071433748742214) (lf 59926403964965)) (node (lf 114912455598217) (lf 8265060166213724373022) (lf 114912455598217) (lf 114912455598217)) (node (lf 1013431976714764496) (lf 138552827412566) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 96217938911367) (lf 3359055) (lf 9003083042754686468110) (lf 96217938911367)) (node (lf 134702322573461) (lf 131954482479182) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712209) (lf 1008900882987483180) (lf 1712209) (lf 1712209)) (node (lf 16577847527) (lf 1130493676355878932) (lf 16577847527) (lf 16577847527))) (node (node (lf 87421443301511) (lf 3359103) (lf 114360350015526) (lf 87421443301511)) (node (lf 94905178124558540946620442) (lf 7527055291976643887128) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9003002018649834406036) (lf 117659824472116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 131957436268718) (lf 1130538757541249062) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 8117414155484147122316) (lf 89620667678748) (lf 8560172045895129923620) (lf 8117414155484147122316)) (node (lf 1614019) (lf 7822284264148849655836) (lf 1614019) (lf 1614019)) (node (lf 1007709) (lf 138551351017536) (lf 1007709) (lf 1007709)) (node (lf 2072827) (lf 118756383326216) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 8781325797102559870990) (lf 13356032135)) (node (lf 1433647) (lf 1008911876090257472) (lf 1433647) (lf 1433647)) (node (lf 7181279307) (lf 123155906297886) (lf 7181279307) (lf 7181279307)) (node (lf 1990885) (lf 1130484879457419272) (lf 1990885) (lf 1990885))) (node (node (lf 149538950184968) (lf 3490135) (lf 7305649324896429572116) (lf 149538950184968)) (node (lf 65424767508519) (lf 1080981565829988419) (lf 65424767508519) (lf 65424767508519)) (node (lf 101553901350691461298487368) (lf 7896071250339426730030) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175145189) (lf 1130512368188047382) (lf 16175145189) (lf 16175145189))) (node (node (lf 13745439023113) (lf 900803493190197272) (lf 108864805060676) (lf 13745439023113)) (node (lf 9224227824150015983770) (lf 900803493592891416) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 119311441748119) (lf 9298059833138968330294) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074449) (lf 1107993268392067099) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 417827) (lf 107212987547678) (lf 9002947947960004640806) (lf 417827)) (node (lf 7822338331541218279556) (lf 963856087936253980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056403) (lf 1008918473160114252) (lf 2056403) (lf 2056403)) (node (lf 8523849793) (lf 8560172030501967134728) (lf 8523849793) (lf 8523849793)))))) (node (node (node (node (node (lf 155653) (lf 8389533761) (lf 8560181037701221892104) (lf 155653)) (node (lf 1351717) (lf 10940039198) (lf 7305793459875714990136) (lf 1351717)) (node (lf 47834058006599) (lf 8855392004271011168284) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810525) (lf 116561923440716) (lf 1810525) (lf 1810525))) (node (node (lf 4899151881) (lf 3375413) (lf 107761669537806) (lf 4899151881)) (node (lf 11142328850567594852390) (lf 12885450816) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388921925) (lf 1080950780444147742) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892547) (lf 1130504670667014152) (lf 1892547) (lf 1892547))) (node (node (lf 12013707411) (lf 3391835) (lf 8707908119275567382548) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 117656200593475) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329734856) (lf 109962840309806) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040960235) (lf 1130537656955863062) (lf 16040960235) (lf 16040960235))) (node (node (lf 48932092846103) (lf 954846689523949592) (lf 134153572876356) (lf 48932092846103)) (node (lf 8389140541) (lf 8265060162915189489688) (lf 8389140541) (lf 8389140541)) (node (lf 135804250415255) (lf 12214452278) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175145169) (lf 1130533262130511942) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 1597579) (lf 3293449) (lf 8781695088973470040072) (lf 1597579)) (node (lf 100617059360903) (lf 1080958476085649452) (lf 7674737355146901635140) (lf 100617059360903)) (node (lf 44535120453641) (lf 8264916051025648255006) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980353237) (lf 1080980466318344270) (lf 16980353237) (lf 16980353237))) (node (node (lf 7453250302387237781643) (lf 3522875) (lf 6789149494732342476814) (lf 7453250302387237781643)) (node (lf 16174817453) (lf 13422362691) (lf 16174817453) (lf 16174817453)) (node (lf 112713566560397) (lf 7896071249239915102252) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852564517) (lf 9396248588) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108525670547) (lf 3211625) (lf 7305649325995941199894) (lf 117108525670547)) (node (lf 35737953558553) (lf 1335422) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327403610181) (lf 123156980039726) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057873101) (lf 13959913552) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 119309428007049) (lf 810733699330375708) (lf 129756868477016) (lf 119309428007049)) (node (lf 1564735) (lf 6346391615862070296604) (lf 1564735) (lf 1564735)) (node (lf 48934106603593) (lf 8265042170506912530496) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664576181) (lf 1130534364192292972) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 91268860657676) (lf 13221568645)) (node (lf 15637880969) (lf 819754099167117364) (lf 8560226107782356140102) (lf 15637880969)) (node (lf 119310502125765) (lf 8855256897381701435422) (lf 119310502125765) (lf 119310502125765)) (node (lf 15101321431) (lf 117661971955796) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828892453707914) (lf 3293511) (lf 9076689875064563744782) (lf 918828892453707914)) (node (lf 29140480991253) (lf 13691805772) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523106831) (lf 11543363628) (lf 44535523106831) (lf 44535523106831)) (node (lf 7047274535) (lf 1130517865209397262) (lf 7047274535) (lf 7047274535))) (node (node (lf 30238650343447) (lf 3162487) (lf 108862657576996) (lf 30238650343447)) (node (lf 516157) (lf 8855148807692109463576) (lf 516157) (lf 516157)) (node (lf 121510599237829) (lf 9298059832039456702516) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826572574799) (lf 1130504672546062372) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10478020865789331144716) (lf 963856087936163868) (lf 8560036937906308562980) (lf 10478020865789331144716)) (node (lf 12819226783) (lf 9297942725255005323292) (lf 12819226783) (lf 12819226783)) (node (lf 119311441666201) (lf 116561118134336) (lf 119311441666201) (lf 119311441666201)) (node (lf 135805189939383) (lf 8707529810309797806088) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4764917767) (lf 3162407) (lf 8707908114877520871436) (lf 4764917767)) (node (lf 11068532857727317475340) (lf 13087719478) (lf 9003056057440805912656) (lf 11068532857727317475340)) (node (lf 119311039013001) (lf 1008893184392675358) (lf 119311039013001) (lf 119311039013001)) (node (lf 123709823844560) (lf 138553498501216) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 95668115988614) (lf 3244369) (lf 101165002326036) (lf 95668115988614)) (node (lf 134702322458773) (lf 138551552344142) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843434569) (lf 1135001672554086444) (lf 62127843434569) (lf 62127843434569)) (node (lf 15503777959) (lf 1130522263658627092) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782161559) (lf 3539327) (lf 134151559610406) (lf 118209782161559)) (node (lf 2056381) (lf 7084360455804573614104) (lf 2056381) (lf 2056381)) (node (lf 48934106488855) (lf 131953475846196) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211053) (lf 1130531062167699512) (lf 7584211053) (lf 7584211053))) (node (node (lf 10551960982613777399830) (lf 810734798842003486) (lf 8707755005684329529380) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 7527172387765978988572) (lf 46734412161093) (lf 46734412161093)) (node (lf 104576584825608356753915930) (lf 1008916274136858696) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852565098911132447113276) (lf 135249057988616) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 9076689871766028861448) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 1135014319085289502) (lf 7674737348549831868472) (lf 12148121765)) (node (lf 1035945575462789314) (lf 8855446047466539712540) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6510321693) (lf 963882478899740748) (lf 6510321693) (lf 6510321693))) (node (node (lf 13490004103) (lf 3506485) (lf 127552879132686) (lf 13490004103)) (node (lf 11745419407) (lf 1135014321366990912) (lf 11745419407) (lf 11745419407)) (node (lf 44535388872717) (lf 8264925065921484406828) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925283) (lf 1130522262853320712) (lf 1925283) (lf 1925283))) (node (node (lf 7748434236364146507923) (lf 3539291) (lf 107762206408726) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 1135030262339436640) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 963865983540903982) (lf 5839167571) (lf 5839167571)) (node (lf 1941613) (lf 11141341222) (lf 1941613) (lf 1941613))) (node (node (lf 48932092846089) (lf 13087473688) (lf 127556637229126) (lf 48932092846089)) (node (lf 8389107757) (lf 10201186328) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068487) (lf 9298113876334496874550) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 1130533262801600592) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1089541) (lf 3408145) (lf 9003074032256896827400) (lf 1089541)) (node (lf 12416508069) (lf 1135001672419401772) (lf 9002902928456405270596) (lf 12416508069)) (node (lf 48933703852101) (lf 7084333437505344225310) (lf 48933703852101) (lf 48933703852101)) (node (lf 16980353181) (lf 14362001486) (lf 16980353181) (lf 16980353181))) (node (node (lf 5167620109) (lf 3440961) (lf 8781478919489890746382) (lf 5167620109)) (node (lf 3691421747) (lf 109959619084355) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 864785694911365164) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241477) (lf 1130511268005314572) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108257235077) (lf 3244397) (lf 7674593214670058078230) (lf 117108257235077)) (node (lf 1405158271937314840) (lf 138546921832515) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 102762974726248130400632900) (lf 138550143057966) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057823949) (lf 15570526312) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7969822186296669536392) (lf 878307490923020316) (lf 129757942218856) (lf 7969822186296669536392)) (node (lf 8523358271) (lf 8855148809891132719132) (lf 8523358271) (lf 8523358271)) (node (lf 53332287332425) (lf 7896125303430559924288) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513980596) (lf 1130538762775740532) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 114358605185036) (lf 11074183301)) (node (lf 3020251147) (lf 918833290969448500) (lf 9076734941847163109446) (lf 3020251147)) (node (lf 128107132035271) (lf 864777995108745246) (lf 128107132035271) (lf 128107132035271)) (node (lf 6510338137) (lf 1080980467258097748) (lf 6510338137) (lf 6510338137))) (node (node (lf 3154239499) (lf 3457353) (lf 8560262105793049591822) (lf 3154239499)) (node (lf 64325255864357) (lf 112163273293900) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028197523471) (lf 9298113870836938735660) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986798663) (lf 1071941932995690510) (lf 7986798663) (lf 7986798663))) (node (node (lf 84022336846697872777953286) (lf 3449251) (lf 129753378816036) (lf 84022336846697872777953286)) (node (lf 1007677) (lf 7527046284777389129752) (lf 1007677) (lf 1007677)) (node (lf 119311307415701) (lf 963869282075787316) (lf 119311307415701) (lf 119311307415701)) (node (lf 61030076637231) (lf 1130512369261789222) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 85837127663780156267462668) (lf 1080949679992627228) (lf 8560118002699601379364) (lf 85837127663780156267462668)) (node (lf 12953575609) (lf 8855247889082935050268) (lf 12953575609) (lf 12953575609)) (node (lf 123709622395033) (lf 963875881829974080) (lf 123709622395033) (lf 123709622395033)) (node (lf 1112522164304265398) (lf 7674521149379438624776) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 8781316789903305113614) (lf 11208302727)) (node (lf 15906218155) (lf 918839882200670272) (lf 9076870055333542608976) (lf 15906218155)) (node (lf 7969930299079227113608) (lf 86869874950174) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 942183) (lf 16107159664) (lf 942183) (lf 942183))) (node (node (lf 5435940873) (lf 3473749) (lf 118757188632596) (lf 5435940873)) (node (lf 9002839869819446395028) (lf 1008922871206674499) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7583965263) (lf 819750794927980590) (lf 7583965263) (lf 7583965263)) (node (lf 1621357445551800420) (lf 1130537656821645332) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 6715326495144419672198) (lf 711652308504789016) (lf 114361557975096) (lf 6715326495144419672198)) (node (lf 2056383) (lf 100065759117336) (lf 2056383) (lf 2056383)) (node (lf 103367511432038939215151174) (lf 7379562420672666271798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584211025) (lf 1130538758749208632) (lf 7584211025) (lf 7584211025))) (node (node (lf 855771350710796430) (lf 900806791725080606) (lf 9076861023945032040484) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 7822338307344378200092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056413) (lf 8855401035659521736776) (lf 2056413) (lf 2056413)) (node (lf 1139548161054572732) (lf 8707610875103090622472) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8781587002582412951560) (lf 1335429)) (node (lf 8412526040113556504708) (lf 783720904101576748) (lf 7969930289725995352120) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 131951865233436) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389369933) (lf 1008918475173527628) (lf 8389369933) (lf 8389369933))) (node (node (lf 13490135177) (lf 3424567) (lf 135249460641806) (lf 13490135177)) (node (lf 1433773) (lf 918844280247222339) (lf 1433773) (lf 1433773)) (node (lf 100344237589254090412032012) (lf 8855247897879028072492) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1876069) (lf 1130537656016338952) (lf 1876069) (lf 1876069))) (node (node (lf 46731190542357) (lf 3473761) (lf 127553416003606) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 16107462768) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309199059) (lf 1135002771931119662) (lf 16309199059) (lf 16309199059)) (node (lf 62129722466349) (lf 16845832248) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10330573028832560971784) (lf 734173611149213724) (lf 135253218738246) (lf 10330573028832560971784)) (node (lf 12953559197) (lf 117657945423896) (lf 12953559197) (lf 12953559197)) (node (lf 9076798002144061571270) (lf 963870384271835190) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 1130531064315183192) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630585349) (lf 3522835) (lf 81373255860236) (lf 4630585349)) (node (lf 1908903) (lf 918829992434565166) (lf 8781587035567761784900) (lf 1908903)) (node (lf 48933166948361) (lf 8264925058224903012382) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523620447) (lf 123153758814286) (lf 8523620447) (lf 8523620447))) (node (node (lf 112710479093899) (lf 3178821) (lf 7969876223440722624526) (lf 112710479093899)) (node (lf 12148170899) (lf 954875282128011340) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 7896125292435443646508) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676901) (lf 1071941932861472780) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136348821) (lf 3359091) (lf 7674737329858134196246) (lf 117110136348821)) (node (lf 12953526455) (lf 8855139800492854706200) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726246480931749908) (lf 100067638165556) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104127393965) (lf 15973179502) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 253979) (lf 918820090991370268) (lf 134156257230956) (lf 253979)) (node (lf 4228243487) (lf 8264916049926136627228) (lf 4228243487) (lf 4228243487)) (node (lf 12691760790363645214744) (lf 918839885556187200) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1135041811574325428) (lf 7674476113383164837896) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 130851279847436) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 12080930868) (lf 8707908146763358076998) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 9298023791147809767454) (lf 128106595147913) (lf 128106595147913)) (node (lf 12986944728738600517712) (lf 123159664394326) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43433863667727) (lf 3457357) (lf 8707908115977032499214) (lf 43433863667727)) (node (lf 93089501971846011145191444) (lf 123156241842254) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929465358) (lf 8855446056262632734764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577798375) (lf 1130485979774369812) (lf 16577798375) (lf 16577798375))) (node (node (lf 87421443301523) (lf 3416479) (lf 101166210285606) (lf 87421443301523)) (node (lf 417835) (lf 94568200896536) (lf 417835) (lf 417835)) (node (lf 134704470204565) (lf 98964502855732) (lf 134704470204565) (lf 134704470204565)) (node (lf 131957436268774) (lf 1130533259983028262) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 990878240020267148) (lf 1134996726765027356) (lf 9076626836764408348708) (lf 990878240020267148)) (node (lf 581699) (lf 100066027552796) (lf 581699) (lf 581699)) (node (lf 778333) (lf 1008911878103760960) (lf 778333) (lf 778333)) (node (lf 1024123) (lf 107761266884616) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355835527) (lf 3457325) (lf 7305586271203111387150) (lf 13355835527)) (node (lf 12684992653) (lf 107215269249088) (lf 9003074085033454960744) (lf 12684992653)) (node (lf 8560262142083443753096) (lf 117658348077086) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 106994141370981130044981282) (lf 137999849668635) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1225023080049508360) (lf 3408215) (lf 134150351650836) (lf 1225023080049508360)) (node (lf 31339772796967) (lf 14228676692) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965261) (lf 7527136368864564609070) (lf 7583965261) (lf 7583965261)) (node (lf 1621357445551784008) (lf 1130494776001740822) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 7896026205551489900678) (lf 819744752580083736) (lf 130854232637496) (lf 7896026205551489900678)) (node (lf 1400987) (lf 105563317338136) (lf 1400987) (lf 1400987)) (node (lf 103367511432038939215052822) (lf 105565330604086) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192107241) (lf 1130531062973005892) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8191210140077751713934) (lf 918841536971112478) (lf 7969930279830390702118) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 112160655638556) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056415) (lf 1080973870188331080) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 7305793433487435923464) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 8707836055084459556872) (lf 1335431)) (node (lf 10847144907794593103878) (lf 918841537910636588) (lf 9002947957855609290808) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 10470015004) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101305037) (lf 138552156323916) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476770955) (lf 3359035) (lf 7305649321597894688782) (lf 11476770955)) (node (lf 1974447) (lf 954873077803057219) (lf 1974447) (lf 1974447)) (node (lf 100344827939109294114897932) (lf 100067101294636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047258149) (lf 666609712476880908) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321931657363) (lf 3195235) (lf 135249997512726) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 131952335110256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929188018558074372242) (lf 8855401021365870575662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110016824881924623630630988) (lf 16845930564) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 119307280507017) (lf 774704902311346204) (lf 130855843250256) (lf 119307280507017)) (node (lf 16980091061) (lf 1080947481909264408) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061472918) (lf 131953610063926) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329300533) (lf 1130538760896692312) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 7305586270103599759372) (lf 4630683653)) (node (lf 1908901) (lf 1008901984982138926) (lf 8781623064364780814404) (lf 1908901)) (node (lf 57729796874249) (lf 783713205037154334) (lf 57729796874249) (lf 57729796874249)) (node (lf 6376054815) (lf 16912449614) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552966797) (lf 3162439) (lf 7674737325460087685134) (lf 112711552966797)) (node (lf 8929043885775664726162) (lf 963882483530252364) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 9298077842039919706156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1892455) (lf 10403037198) (lf 1892455) (lf 1892455))) (node (node (lf 7822230218758660702340) (lf 3228021) (lf 9076897045045469675542) (lf 7822230218758660702340)) (node (lf 106115288703129) (lf 7084261376612771282968) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311307530389) (lf 105565196386356) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298240007368015970476) (lf 16509747227) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1302683) (lf 107212853329948) (lf 135256305746036) (lf 1302683)) (node (lf 12953575599) (lf 783712102304301084) (lf 12953575599) (lf 12953575599)) (node (lf 119311441764553) (lf 1080969471202017344) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975031351) (lf 78074452492296) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1543626759) (lf 3227941) (lf 8707754992490189996044) (lf 1543626759)) (node (lf 59927477723173) (lf 864791194952532022) (lf 8560262142076933308496) (lf 59927477723173)) (node (lf 128107668906181) (lf 8855355976573503766558) (lf 128107668906181) (lf 128107668906181)) (node (lf 1013431976714764496) (lf 14362329174) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 783713206178758790) (lf 3408207) (lf 9076870019049658892302) (lf 783713206178758790)) (node (lf 103916265447573) (lf 1335374) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535523156041) (lf 131952938975276) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911047) (lf 1130494775867523092) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615985504407) (lf 3383707) (lf 118758396592166) (lf 100615985504407)) (node (lf 1564861) (lf 783709903281045528) (lf 1564861) (lf 1564861)) (node (lf 9002984002601856041108) (lf 963869284760207412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 131957436235950) (lf 1130511270958104632) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302559) (lf 85770363232284) (lf 8781532974780047196196) (lf 1302559)) (node (lf 1630403) (lf 7896071240443822080028) (lf 1630403) (lf 1630403)) (node (lf 761883) (lf 12885934144) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 127552476479496) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7305658333200028598407) (lf 3408175) (lf 9076473702282449567758) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 1080969474624847936) (lf 25841409253391) (lf 25841409253391)) (node (lf 5167996939) (lf 9298167906335885885470) (lf 5167996939) (lf 5167996939)) (node (lf 1876163) (lf 1130485978969063432) (lf 1876163) (lf 1876163))) (node (node (lf 1204243) (lf 3539287) (lf 8560027921910960783380) (lf 1204243)) (node (lf 65424767508503) (lf 14362632278) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556937) (lf 8265006131814288850990) (lf 123709085556937) (lf 123709085556937)) (node (lf 15638241481) (lf 1130517865746268182) (lf 15638241481) (lf 15638241481))) (node (node (lf 31337759301653) (lf 918823944382414872) (lf 114362363281476) (lf 31337759301653)) (node (lf 1548349) (lf 8855337958876459368472) (lf 1548349) (lf 1548349)) (node (lf 122610110881991) (lf 8265060179407863906358) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194345) (lf 1130538759554515012) (lf 16175194345) (lf 16175194345))) (node (node (lf 1351843) (lf 954849988058832926) (lf 9076734924254977064998) (lf 1351843)) (node (lf 8412634141899923931268) (lf 1008892084881047580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1728667) (lf 13690847308) (lf 1728667) (lf 1728667)) (node (lf 8523751521) (lf 8707745983091911983112) (lf 8523751521) (lf 8523751521)))))) (node (node (node (node (node (lf 155655) (lf 8389402689) (lf 8707754990291166740488) (lf 155655)) (node (lf 55528894341157) (lf 10603749406) (lf 7674728341350577111096) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 116558702215196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510321749) (lf 9298113888429124780108) (lf 6510321749) (lf 6510321749))) (node (node (lf 9740205143286557491204) (lf 3391797) (lf 108861181181966) (lf 9740205143286557491204)) (node (lf 11142328850567594852366) (lf 13087801408) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388921869) (lf 138549069316126) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892515) (lf 1130511267736879112) (lf 1892515) (lf 1892515))) (node (node (lf 14161191059) (lf 3440987) (lf 90170020102166) (lf 14161191059)) (node (lf 101717107957911) (lf 15033720928) (lf 101717107957911) (lf 101717107957911)) (node (lf 131955422757064) (lf 112161863598126) (lf 131955422757064) (lf 131955422757064)) (node (lf 15906726091) (lf 1130538756467507222) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759285257) (lf 1080953530968047640) (lf 135253084520516) (lf 31337759285257)) (node (lf 4094074925) (lf 8855355973274968883224) (lf 4094074925) (lf 4094074925)) (node (lf 135804116164807) (lf 1135007169977630774) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085498367919587536) (lf 1130534361642156102) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1335443) (lf 3326217) (lf 9003056017858387312648) (lf 1335443)) (node (lf 127005875364007) (lf 11544059948) (lf 7969885260326791331908) (lf 127005875364007)) (node (lf 57730333745223) (lf 8855211861385427648542) (lf 57730333745223) (lf 57730333745223)) (node (lf 14832803997) (lf 14227767374) (lf 14832803997) (lf 14832803997))) (node (node (lf 1155085) (lf 3350935) (lf 8781397854696597929998) (lf 1155085)) (node (lf 1974465) (lf 13423370312) (lf 1974465) (lf 1974465)) (node (lf 130305886871693) (lf 8265006130714777223212) (lf 130305886871693) (lf 130305886871693)) (node (lf 6778560549) (lf 16845471756) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321931657349) (lf 3260777) (lf 8560027923010472411158) (lf 86321931657349)) (node (lf 35737953542169) (lf 1032259) (lf 35737953542169) (lf 35737953542169)) (node (lf 48933972254741) (lf 9298167915131978907694) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104127639757) (lf 14496235547) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 828746454143238280) (lf 819740898585133084) (lf 130856380121176) (lf 828746454143238280)) (node (lf 4362592311) (lf 7526983236581629083676) (lf 4362592311) (lf 4362592311)) (node (lf 48934106603545) (lf 109964048269376) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104664461493) (lf 1130537662727225452) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 101164465455116) (lf 10000375941)) (node (lf 1044936279761125512) (lf 864790095440904244) (lf 8707800060372300988486) (lf 1044936279761125512)) (node (lf 128106595147973) (lf 100066161770526) (lf 128106595147973) (lf 128106595147973)) (node (lf 15101321375) (lf 123159530176596) (lf 15101321375) (lf 15101321375))) (node (node (lf 7527046286980775231620) (lf 3342663) (lf 8707800029585975410702) (lf 7527046286980775231620)) (node (lf 64324987412517) (lf 1135019264605519939) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028331806735) (lf 94566456344620) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986864231) (lf 1130522263255973902) (lf 7986864231) (lf 7986864231))) (node (node (lf 47830836387863) (lf 3252619) (lf 114360215797796) (lf 47830836387863)) (node (lf 499763) (lf 86871619387416) (lf 499763) (lf 499763)) (node (lf 134705007239381) (lf 8265060178308352278580) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826572574767) (lf 1130537657895387172) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10478164980977407000588) (lf 963877533110681628) (lf 7231952429390097743908) (lf 10478164980977407000588)) (node (lf 864796144030826654) (lf 783712105525526556) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709622493385) (lf 9298113881832055013440) (lf 123709622493385) (lf 123709622493385)) (node (lf 135805928259798) (lf 82472499068936) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 4765048839) (lf 3211559) (lf 8781695091172493295628) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 100064014393398) (lf 9076843033735778336848) (lf 11068532865973856059404)) (node (lf 128107132035209) (lf 1080950779504345118) (lf 128107132035209) (lf 128107132035209)) (node (lf 843877) (lf 15033417824) (lf 843877) (lf 843877))) (node (node (lf 783713206178758790) (lf 3375445) (lf 107762072190996) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 10939777102) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436465225) (lf 7896017207143898185774) (lf 5436465225) (lf 5436465225)) (node (lf 9076870068535266164902) (lf 1130531059751780372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118208171532435) (lf 734172511369134104) (lf 135251071254566) (lf 118208171532435)) (node (lf 1564851) (lf 98966247473176) (lf 1564851) (lf 1564851)) (node (lf 65426915254295) (lf 9298239976024551850036) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856946257) (lf 1130533261190987832) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551960982613777399822) (lf 819741998096760862) (lf 9076770951952484466724) (lf 10551960982613777399822)) (node (lf 55531042086981) (lf 8265042150715703230492) (lf 55531042086981) (lf 55531042086981)) (node (lf 1827037) (lf 1080973869248528456) (lf 1827037) (lf 1827037)) (node (lf 139104664527037) (lf 8707601867903835865096) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 7969930263337716285448) (lf 1106053)) (node (lf 15369347237) (lf 89620801896478) (lf 7969885253729721565240) (lf 15369347237)) (node (lf 963880284776317062) (lf 123155772080156) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6241820749) (lf 8855446073854818779212) (lf 6241820749) (lf 6241820749))) (node (node (lf 10268778629) (lf 3522869) (lf 129751902421006) (lf 10268778629)) (node (lf 16040452263) (lf 105564056043584) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162573) (lf 95669054717996) (lf 59928820162573) (lf 59928820162573)) (node (lf 1990851) (lf 1130531058946473992) (lf 1990851) (lf 1990851))) (node (node (lf 1220629) (lf 3318163) (lf 108861718052886) (lf 1220629)) (node (lf 135802102669463) (lf 1135030259721961539) (lf 135802102669463) (lf 135802102669463)) (node (lf 7718215763) (lf 1008901980485697582) (lf 7718215763) (lf 7718215763)) (node (lf 59930564993069) (lf 16845684774) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10330573011789929414664) (lf 1134996726496591896) (lf 129755660517446) (lf 10330573011789929414664)) (node (lf 8389107741) (lf 1134990677303214104) (lf 8389107741) (lf 8389107741)) (node (lf 122609976533143) (lf 8855401025763917086774) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662547) (lf 1130534362313244752) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 872488965) (lf 3457297) (lf 9076897037348888281096) (lf 872488965)) (node (lf 11208532105) (lf 94568939765804) (lf 7969930296323065118788) (lf 11208532105)) (node (lf 57729796874309) (lf 7379481342685233922078) (lf 57729796874309) (lf 57729796874309)) (node (lf 1826911) (lf 117656200593486) (lf 1826911) (lf 1826911))) (node (node (lf 5167751181) (lf 3473729) (lf 9076626824669780443150) (lf 5167751181)) (node (lf 7717953587) (lf 109964250038344) (lf 7717953587) (lf 7717953587)) (node (lf 130306155323533) (lf 8265042159511796252716) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241445) (lf 1130512367516958732) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136316053) (lf 3162479) (lf 7674674279463350894614) (lf 117110136316053)) (node (lf 106115288719541) (lf 138551552360572) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762089264516544363790356) (lf 11677974574) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104396091597) (lf 16846225512) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 972878684850667656) (lf 900805692213452828) (lf 134155988795496) (lf 972878684850667656)) (node (lf 4228309039) (lf 86871887822876) (lf 4228309039) (lf 4228309039)) (node (lf 53332287332377) (lf 8265060184905422045248) (lf 53332287332377) (lf 53332287332377)) (node (lf 1135041812513849524) (lf 76974940848136) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 118756651761676) (lf 13221666949)) (node (lf 11745468587) (lf 98961281540148) (lf 8560262136579375169606) (lf 11745468587)) (node (lf 114912455614601) (lf 7896071241543333707806) (lf 114912455614601) (lf 114912455614601)) (node (lf 6510321753) (lf 138552693194836) (lf 6510321753) (lf 6510321753))) (node (node (lf 3154370575) (lf 3375437) (lf 8707836058382994440206) (lf 3154370575)) (node (lf 64325255864341) (lf 116561319460942) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929465414) (lf 954857687458938924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986798631) (lf 1071934784895041550) (lf 7986798631) (lf 7986798631))) (node (node (lf 84023517546408279848181778) (lf 3187075) (lf 130852890460196) (lf 84023517546408279848181778)) (node (lf 516147) (lf 774702704026288152) (lf 516147) (lf 516147)) (node (lf 134704738771093) (lf 1008905279020580916) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826438291503) (lf 1130517866820010022) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 103914386137229) (lf 10940022812) (lf 8707691955289546227748) (lf 103914386137229)) (node (lf 12953559225) (lf 98966515908636) (lf 12953559225) (lf 12953559225)) (node (lf 8265118743802991411352) (lf 8855446067257749012544) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 135805122822326) (lf 8707538817509052563464) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 13355786375) (lf 3375405) (lf 82472901722126) (lf 13355786375)) (node (lf 130303739125901) (lf 918841539252813888) (lf 8707908156658962727000) (lf 130303739125901)) (node (lf 8560226109437932765320) (lf 8855392005370522796062) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 843843) (lf 1135039055949430896) (lf 843843) (lf 843843))) (node (node (lf 5435924489) (lf 3490133) (lf 127553281785876) (lf 5435924489)) (node (lf 9002857884217955877012) (lf 1080980466318344259) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436448841) (lf 7896026214343152943150) (lf 5436448841) (lf 5436448841)) (node (lf 13282160193960349040712) (lf 1130538756333289492) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7895918115861830975622) (lf 774708756306296856) (lf 118759604551736) (lf 7895918115861830975622)) (node (lf 1466539) (lf 864774696573861912) (lf 1466539) (lf 1466539)) (node (lf 103366625961301253300994070) (lf 864791189248278582) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584194665) (lf 1130512371275055172) (lf 7584194665) (lf 7584194665))) (node (node (lf 999886538786652302) (lf 900827138461597726) (lf 7674674288259443916838) (lf 999886538786652302)) (node (lf 117111747322053) (lf 7896125283639350624284) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810587) (lf 963880279876485192) (lf 1810587) (lf 1810587)) (node (lf 1139548160517701820) (lf 7305739390291907379208) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 9002947931467330224136) (lf 1597573)) (node (lf 1368103) (lf 810742501865848876) (lf 8560226100085774745656) (lf 1368103)) (node (lf 1646665) (lf 9298239962830412316700) (lf 1646665) (lf 1646665)) (node (lf 6241755165) (lf 131955086458956) (lf 6241755165) (lf 6241755165))) (node (node (lf 900803497552822404) (lf 3178809) (lf 6125057700878335901710) (lf 900803497552822404)) (node (lf 12953444525) (lf 918844288233209928) (lf 12953444525) (lf 12953444525)) (node (lf 100344827885064449117683724) (lf 98967589650476) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315726437) (lf 1130538755527983112) (lf 7315726437) (lf 7315726437))) (node (node (lf 46732801155093) (lf 3490145) (lf 129752439291926) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 16107044931) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916691) (lf 95665967972398) (lf 14295916691) (lf 14295916691)) (node (lf 68726792429613) (lf 13153894427) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 84122774184073) (lf 711654507528044572) (lf 118761215164496) (lf 84122774184073)) (node (lf 16980123837) (lf 123155503644696) (lf 16980123837) (lf 16980123837)) (node (lf 8191327264458147414166) (lf 8855446061760190873654) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 1130533263338471512) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 7231790286609372577804) (lf 2483134469)) (node (lf 15637880999) (lf 918829986596020270) (lf 9002947964452679057476) (lf 15637880999)) (node (lf 57729259970569) (lf 8855220868584682405918) (lf 57729259970569) (lf 57729259970569)) (node (lf 6510338079) (lf 16107044942) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552835723) (lf 3195205) (lf 8560172033800502018062) (lf 112711552835723)) (node (lf 16308936883) (lf 954875276826345539) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132676) (lf 8265060173910305767468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443547845) (lf 1130537656284774412) (lf 16443547845) (lf 16443547845))) (node (node (lf 6641530511650192507012) (lf 3424627) (lf 8707800033984021921814) (lf 6641530511650192507012)) (node (lf 106115288719513) (lf 85772107743256) (lf 106115288719513) (lf 106115288719513)) (node (lf 102762974726248130400518164) (lf 7822284277342989189172) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298240007368016167116) (lf 16375513115) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 221203) (lf 918841536836894748) (lf 135255768875116) (lf 221203)) (node (lf 8523341871) (lf 8855211860285916020764) (lf 8523341871) (lf 8523341871)) (node (lf 12691792317210438467608) (lf 954868679756595264) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023543) (lf 7969624018563054534664) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543577607) (lf 3522847) (lf 134149814779916) (lf 1543577607)) (node (lf 1417261) (lf 12080144436) (lf 9003056051943247773766) (lf 1417261)) (node (lf 119311039013061) (lf 864777998329970718) (lf 119311039013061) (lf 119311039013061)) (node (lf 123710025179345) (lf 131955757547606) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81605370723245044522893318) (lf 3490125) (lf 8781695092272004923406) (lf 81605370723245044522893318)) (node (lf 93091568025198314593337364) (lf 123151745400899) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929432590) (lf 123156845821996) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638257863) (lf 10403086356) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615582834835) (lf 3441021) (lf 107763280150566) (lf 100615582834835)) (node (lf 352283) (lf 774702707247513624) (lf 352283) (lf 352283)) (node (lf 9003002018649834406084) (lf 8265096207105371308084) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1080995317913796782) (lf 1130534359494672422) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 990895282651873428) (lf 1134992876326379548) (lf 7305793448880598712356) (lf 990895282651873428)) (node (lf 614467) (lf 7527136358968959959068) (lf 614467) (lf 614467)) (node (lf 761939) (lf 131954281152576) (lf 761939) (lf 761939)) (node (lf 1040507) (lf 108860778528776) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208417415) (lf 3506477) (lf 7674521152677973508110) (lf 11208417415)) (node (lf 15906218125) (lf 954868679756505152) (lf 9076897090125446414440) (lf 15906218125)) (node (lf 1663051) (lf 963857190132301854) (lf 1663051) (lf 1663051)) (node (lf 1892581) (lf 1130480481410842632) (lf 1892581) (lf 1892581))) (node (node (lf 149538950201356) (lf 3424599) (lf 135249863294996) (lf 149538950201356)) (node (lf 34638441930791) (lf 1135023662652096579) (lf 34638441930791) (lf 34638441930791)) (node (lf 7583965257) (lf 864786791201767470) (lf 7583965257) (lf 7583965257)) (node (lf 132506789404873) (lf 1130504671606538262) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7896026205551422750854) (lf 819738699561877528) (lf 134152767569976) (lf 7896026205551422750854)) (node (lf 2056363) (lf 9298023787849274884120) (lf 2056363) (lf 2056363)) (node (lf 103367511432038389123694614) (lf 8265042165009354391606) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192107217) (lf 1130533261996294212) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 303139) (lf 89620801503262) (lf 8707800042780114944038) (lf 303139)) (node (lf 117111747289221) (lf 9298077833243826683932) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826971) (lf 138551887888456) (lf 1826971) (lf 1826971)) (node (lf 8523849841) (lf 7674728314962298044424) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 8781623031379431981064) (lf 1597575)) (node (lf 10847144912192639614982) (lf 94568939372588) (lf 9076734934150581715000) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 1134992876461064220) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980386013) (lf 13691240524) (lf 16980386013) (lf 16980386013))) (node (node (lf 13624254603) (lf 3391803) (lf 7969732108252646506510) (lf 13624254603)) (node (lf 16174817455) (lf 1080973872671359048) (lf 16174817455) (lf 16174817455)) (node (lf 114912724082885) (lf 9297978762848117375020) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693637) (lf 666609718919331852) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516071190675) (lf 3309923) (lf 6125057705276382412822) (lf 99516071190675)) (node (lf 1515577) (lf 16912769148) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 117659421818926) (lf 1744981) (lf 1744981)) (node (lf 110016382146554406048989228) (lf 13288128539) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 119309428007063) (lf 878296495806578716) (lf 134154378182736) (lf 119309428007063)) (node (lf 12684992669) (lf 138548666662936) (lf 12684992669) (lf 12684992669)) (node (lf 9076798001593970114710) (lf 9298239977124063477814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329169461) (lf 1130533264412213352) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630814725) (lf 3522841) (lf 7969669056758351577100) (lf 4630814725)) (node (lf 1515657) (lf 11678277678) (lf 8707908145663846449220) (lf 1515657)) (node (lf 57730333745161) (lf 8264952079822667284510) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523604047) (lf 1032270) (lf 8523604047) (lf 8523604047))) (node (node (lf 774704907278172292) (lf 3211591) (lf 7969885230639977381902) (lf 774704907278172292)) (node (lf 1482805) (lf 1008918473160097859) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 918828890439909420) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944167) (lf 9530466318) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822230220957683957892) (lf 3277173) (lf 91270471270436) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 7526983234382605828120) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319301) (lf 864790092957876276) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298226494919463764140) (lf 16510050422) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269907) (lf 954852741669879836) (lf 6789149506826970382372) (lf 1269907)) (node (lf 12953575583) (lf 7822203199355556839452) (lf 12953575583) (lf 12953575583)) (node (lf 119311441764505) (lf 12885540928) (lf 119311441764505) (lf 119311441764505)) (node (lf 13798732086116386390070) (lf 8707502788712033533960) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 9076689873965052117004) (lf 2617368583)) (node (lf 59926403915789) (lf 900819985864613942) (lf 8707836094666878156880) (lf 59926403915789)) (node (lf 119310502109321) (lf 112160789856286) (lf 119310502109321) (lf 119310502109321)) (node (lf 123709958095064) (lf 131956428636256) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 86871016292486) (lf 3457359) (lf 82473304375316) (lf 86871016292486)) (node (lf 101716973625493) (lf 639043) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750412365) (lf 1080958477025542188) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911015) (lf 1130504671472320532) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171548823) (lf 3441023) (lf 127554489745446) (lf 118208171548823)) (node (lf 1548467) (lf 8855220865286147522584) (lf 1548467) (lf 1548467)) (node (lf 9003002018649834291348) (lf 8855446060660679245876) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 131407344877742) (lf 1130512370469748792) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 34636696838159) (lf 107212853723164) (lf 9002893903664964468772) (lf 34636696838159)) (node (lf 1663171) (lf 8265006121918684200988) (lf 1663171) (lf 1663171)) (node (lf 778323) (lf 1135012667670364224) (lf 778323) (lf 778323)) (node (lf 2056427) (lf 129751499767816) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1122313) (lf 3457327) (lf 90169483231246) (lf 1122313)) (node (lf 34637770711055) (lf 1080969471201927232) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980235) (lf 1008893186406088734) (lf 13758980235) (lf 13758980235)) (node (lf 1876131) (lf 10402988040) (lf 1876131) (lf 1876131))) (node (node (lf 1543675923) (lf 3178841) (lf 9076536755975767752724) (lf 1543675923)) (node (lf 65424633258023) (lf 14362001475) (lf 65424633258023) (lf 65424633258023)) (node (lf 132505178579145) (lf 105564793733166) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175145161) (lf 1130531059885998102) (lf 16175145161) (lf 16175145161))) (node (node (lf 48929945346069) (lf 918817891968114712) (lf 118760409858116) (lf 48929945346069)) (node (lf 4362575925) (lf 109961363914776) (lf 4362575925) (lf 4362575925)) (node (lf 122610110881943) (lf 112162400469046) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194321) (lf 1130517868967493702) (lf 16175194321) (lf 16175194321))) (node (node (lf 1368227) (lf 963857187447791646) (lf 8707836071577133973542) (lf 1368227)) (node (lf 8412670170696942895236) (lf 10469621788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056395) (lf 1135019264605536332) (lf 2056395) (lf 2056395)) (node (lf 8523751489) (lf 9002893888271801679880) (lf 8523751489) (lf 8523751489)))))) (node (node (node (node (node (lf 286727) (lf 7584096321) (lf 8781541966586139164680) (lf 286727)) (node (lf 10773348923200854310916) (lf 1134996726899245086) (lf 7969876246530466807864) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 8855401011470265925660) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510321741) (lf 8855401037858544992332) (lf 6510321741) (lf 6510321741))) (node (node (lf 10268778631) (lf 3424565) (lf 114358739402766) (lf 10268778631)) (node (lf 11745452199) (lf 1135012670153392192) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 10604232734) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990891) (lf 1130512367248523272) (lf 1990891) (lf 1990891))) (node (node (lf 12013723795) (lf 3473755) (lf 91269531746326) (lf 12013723795)) (node (lf 105015777091735) (lf 15033172035) (lf 105015777091735) (lf 105015777091735)) (node (lf 131956429430988) (lf 9298077843139431333934) (lf 131956429430988) (lf 131956429430988)) (node (lf 15906726059) (lf 11007123492) (lf 15906726059) (lf 15906726059))) (node (node (lf 48929945329673) (lf 10939990040) (lf 114362497499206) (lf 48929945329673)) (node (lf 4094074909) (lf 112160387203096) (lf 4094074909) (lf 4094074909)) (node (lf 118211661586583) (lf 100064014483510) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913395) (lf 1130537660177088582) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597587) (lf 3162383) (lf 9076842994153359736840) (lf 1597587)) (node (lf 8486322024707295297670) (lf 11543273516) (lf 8560181070686570725444) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 94568603549726) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980353229) (lf 1135023662652096590) (lf 16980353229) (lf 16980353229))) (node (node (lf 3020005381) (lf 3375425) (lf 9076545759876487626766) (lf 3020005381)) (node (lf 131954281660588) (lf 1135017068199903304) (lf 131954281660588) (lf 131954281660588)) (node (lf 121510062301381) (lf 105564659515436) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906709733) (lf 1130494775330652172) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516339658901) (lf 3309929) (lf 9076536757075279380502) (lf 99516339658901)) (node (lf 1405154423445291032) (lf 1597566) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 64327403610133) (lf 1008901982499110958) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127639725) (lf 14496784472) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 972861642219094152) (lf 864780749122306076) (lf 134154915053656) (lf 972861642219094152)) (node (lf 4362592303) (lf 7895918118056491204636) (lf 4362592303) (lf 4362592303)) (node (lf 53332287348761) (lf 918839882334961728) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664330421) (lf 1130537662861443182) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 107761535320076) (lf 11074117765)) (node (lf 1400875) (lf 864790088998453300) (lf 8781587036667273412678) (lf 1400875)) (node (lf 110514274869385) (lf 9297978755151535980574) (lf 110514274869385) (lf 110514274869385)) (node (lf 14967038111) (lf 131955623329876) (lf 14967038111) (lf 14967038111))) (node (node (lf 918828892453707908) (lf 3375433) (lf 8781587005880947834894) (lf 918828892453707908)) (node (lf 33538930286629) (lf 1135019269370642508) (lf 33538930286629) (lf 33538930286629)) (node (lf 61028197556295) (lf 8265096202707324796972) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449927751) (lf 1130531059349127182) (lf 7449927751) (lf 7449927751))) (node (node (lf 47832447000599) (lf 3277175) (lf 118758262374436) (lf 47832447000599)) (node (lf 499755) (lf 711652312464211992) (lf 499755) (lf 499755)) (node (lf 121510599237781) (lf 112162266251316) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856700463) (lf 1130504672680280102) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10478164998020038606868) (lf 1008895937198424092) (lf 7305739405685070168100) (lf 10478164998020038606868)) (node (lf 1581121) (lf 7084360458003596869660) (lf 1581121) (lf 1581121)) (node (lf 123709622493337) (lf 954868682575216704) (lf 123709622493337) (lf 123709622493337)) (node (lf 135805928259766) (lf 6124994647185017716744) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 8781713105571002810380) (lf 9597689991)) (node (lf 11068532865973856010252) (lf 900827140743299136) (lf 8781713142954398154832) (lf 11068532865973856010252)) (node (lf 128107668906121) (lf 10603839518) (lf 128107668906121) (lf 128107668906121)) (node (lf 942181) (lf 1135030259856408672) (lf 942181) (lf 942181))) (node (node (lf 1006739465) (lf 3391829) (lf 108861583835156) (lf 1006739465)) (node (lf 9002857885867424759972) (lf 8456355907) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192783) (lf 8264952088618760306734) (lf 62128917192783) (lf 62128917192783)) (node (lf 1908841) (lf 1130533258775068692) (lf 1908841) (lf 1908841))) (node (node (lf 118208171532423) (lf 702645109250031640) (lf 107764488110136) (lf 118208171532423)) (node (lf 1564843) (lf 7379517368183718068248) (lf 1564843) (lf 1564843)) (node (lf 65426781003799) (lf 138550545711156) (lf 65426781003799) (lf 65426781003799)) (node (lf 7584211049) (lf 1130534360702631992) (lf 7584211049) (lf 7584211049))) (node (node (lf 86441664369572064459407374) (lf 864780749256523806) (lf 8707908128071660404772) (lf 86441664369572064459407374)) (node (lf 46734412128261) (lf 109961632350236) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810643) (lf 13422411848) (lf 1810643) (lf 1810643)) (node (lf 1139548161054703836) (lf 7305658325498614562824) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 8560226073697495678984) (lf 1138821)) (node (lf 12148056197) (lf 86869874860062) (lf 8560181064089500958776) (lf 12148056197)) (node (lf 1035937878814244998) (lf 9298167905236374257692) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389369941) (lf 123158993305676) (lf 8389369941) (lf 8389369941))) (node (node (lf 110511187370117) (lf 3359031) (lf 130851414065166) (lf 110511187370117)) (node (lf 16040452239) (lf 105561572532288) (lf 16040452239) (lf 16040452239)) (node (lf 59928551661581) (lf 7896017206044386557996) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990819) (lf 1130533257969762312) (lf 1990819) (lf 1990819))) (node (node (lf 46731190509587) (lf 3375457) (lf 114359276273686) (lf 46731190509587)) (node (lf 135801968320663) (lf 123156242088032) (lf 135801968320663) (lf 135801968320663)) (node (lf 7718232147) (lf 1080959575597367342) (lf 7718232147) (lf 7718232147)) (node (lf 68727060930637) (lf 12348489755) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10330573028832560988180) (lf 1134990677303123992) (lf 130855172161606) (lf 10330573028832560988180)) (node (lf 12953559221) (lf 83571340066840) (lf 12953559221) (lf 12953559221)) (node (lf 135804653068439) (lf 117659958689846) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443662515) (lf 1130537660848177232) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409359877) (lf 3490065) (lf 78074720927756) (lf 1409359877)) (node (lf 1515687) (lf 810743601377476654) (lf 8560226106682844512324) (lf 1515687)) (node (lf 44535120437257) (lf 783713201815928862) (lf 44535120437257) (lf 44535120437257)) (node (lf 6510338135) (lf 15033172046) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217805837) (lf 3522881) (lf 7305793436785970806798) (lf 42334217805837)) (node (lf 7717969971) (lf 112155421147203) (lf 7717969971) (lf 7717969971)) (node (lf 130306960629957) (lf 109962706092076) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443613413) (lf 1130531059214909452) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339626117) (lf 3285391) (lf 9076626829067826954262) (lf 99516339626117)) (node (lf 12416639157) (lf 6346382606463792283672) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400632852) (lf 7896026217641687826484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104396091565) (lf 15838961772) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 972878684850651272) (lf 900827138327379996) (lf 135255500439656) (lf 972878684850651272)) (node (lf 4228309023) (lf 7527046286976412385308) (lf 4228309023) (lf 4228309023)) (node (lf 48933972287513) (lf 112163071557696) (lf 48933972287513) (lf 48933972287513)) (node (lf 1103514964915290292) (lf 7231754255613330292744) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 127552744914956) (lf 13221798021)) (node (lf 11611234443) (lf 1008905279020490804) (lf 8707836089169320017990) (lf 11611234443)) (node (lf 128107668906183) (lf 8265006123018195828766) (lf 128107668906183) (lf 128107668906183)) (node (lf 6510321745) (lf 14228111444) (lf 6510321745) (lf 6510321745))) (node (node (lf 5301854223) (lf 3391821) (lf 8781623034677966864398) (lf 5301854223)) (node (lf 64325524299813) (lf 117653516173379) (lf 64325524299813) (lf 64325524299813)) (node (lf 100948774286038799349235726) (lf 117659287601196) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 6912794663) (lf 1130534357884059662) (lf 6912794663) (lf 6912794663))) (node (node (lf 84023517546404981246148614) (lf 3219847) (lf 134151425392676) (lf 84023517546404981246148614)) (node (lf 516139) (lf 7895981166252251250712) (lf 516139) (lf 516139)) (node (lf 134705007206597) (lf 1080962874132250676) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826438094895) (lf 1130522264866586662) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 121506572181645) (lf 10469531676) (lf 8781478931584518651940) (lf 121506572181645)) (node (lf 106115624304824) (lf 810733703289798684) (lf 106115624304824) (lf 106115624304824)) (node (lf 1008925627905638552) (lf 123158187999296) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1112522164304265398) (lf 90169080578056) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10134610055) (lf 3391789) (lf 6124994650483552600078) (lf 10134610055)) (node (lf 11611185293) (lf 105564055650368) (lf 9076843038133824847960) (lf 11611185293)) (node (lf 8560262138234951729288) (lf 116558836432926) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 876611) (lf 16912466044) (lf 876611) (lf 876611))) (node (node (lf 149534520999944) (lf 3539285) (lf 129752305074196) (lf 149534520999944)) (node (lf 9002857885867424645268) (lf 14228414548) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192781) (lf 8264961095818015064110) (lf 62128917192781) (lf 62128917192781)) (node (lf 1621353597059760200) (lf 10403102742) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7896026205551489900690) (lf 810737553325326360) (lf 127555697705016) (lf 7896026205551489900690)) (node (lf 1466523) (lf 7822284261949826400280) (lf 1466523) (lf 1466523)) (node (lf 103367511432038939215151126) (lf 7896071254737473241142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722695761) (lf 1130517868833275972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 999903581552459926) (lf 918823944785068062) (lf 7674728331454972461094) (lf 999903581552459926)) (node (lf 112713432342661) (lf 8265060165114212745244) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827027) (lf 123158724870216) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 7674674271766769500168) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 9076734907762302648328) (lf 1138823)) (node (lf 10846928735012479320070) (lf 900814488306475052) (lf 8707800052675719594040) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 1080949680932519964) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389369885) (lf 9298239989218691383372) (lf 8389369885) (lf 8389369885))) (node (node (lf 1138699) (lf 3211577) (lf 6789140487533087719438) (lf 1138699)) (node (lf 16174669997) (lf 109956397858883) (lf 16174669997) (lf 16174669997)) (node (lf 100344827939109294114947084) (lf 810742499382820908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852597349) (lf 698136016963354636) (lf 7852597349) (lf 7852597349))) (node (node (lf 46732801187861) (lf 3514795) (lf 130851950936086) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 16107724912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309215443) (lf 8855392014166615818286) (lf 16309215443) (lf 16309215443)) (node (lf 59930162339885) (lf 13154607172) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 101715094462613) (lf 878288799225069596) (lf 127557308317776) (lf 101715094462613)) (node (lf 12685058221) (lf 131951596797976) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061571222) (lf 123157516910646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329415221) (lf 1130534362850115672) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 4630618117) (lf 3162391) (lf 82472767504396) (lf 4630618117)) (node (lf 1515685) (lf 107214061289518) (lf 9076734940747651481668) (lf 1515685)) (node (lf 57730333810761) (lf 95668115193886) (lf 57730333810761) (lf 57730333810761)) (node (lf 6376054863) (lf 1135039055815114830) (lf 6376054863) (lf 6376054863))) (node (node (lf 95118293049477) (lf 3293509) (lf 8707745986390446866446) (lf 95118293049477)) (node (lf 12282388627) (lf 954875284275494988) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 8855355984270085161004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443547813) (lf 1130538755796418572) (lf 16443547813) (lf 16443547813))) (node (node (lf 7822122132367603810436) (lf 3539315) (lf 8707836062781040951318) (lf 7822122132367603810436)) (node (lf 12416639129) (lf 6346391613663047041048) (lf 12416639129) (lf 12416639129)) (node (lf 119311307530437) (lf 8265006135112823734324) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298240007368016167084) (lf 16375832692) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 221195) (lf 89620667285532) (lf 134156391448686) (lf 221195)) (node (lf 8523341855) (lf 94568469331996) (lf 8523341855) (lf 8523341855)) (node (lf 12691792317210304249880) (lf 963875879145553984) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 69826975260759) (lf 8559919828922833928200) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 135249326424076) (lf 2617319431)) (node (lf 24741897609229) (lf 1135006073083625524) (lf 9076843028238220197958) (lf 24741897609229)) (node (lf 128107132035269) (lf 109961766567966) (lf 128107132035269) (lf 128107132035269)) (node (lf 123709890961617) (lf 1080981566769725526) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 96217938911371) (lf 3539277) (lf 8781713106670514438158) (lf 96217938911371)) (node (lf 101716973740181) (lf 131948912164931) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364644899552838074382) (lf 9298167914032467279916) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15638257831) (lf 16845537300) (lf 15638257831) (lf 15638257831))) (node (node (lf 118207768879251) (lf 3473789) (lf 108862791794726) (lf 118207768879251)) (node (lf 1007659) (lf 7084333434206809341976) (lf 1007659) (lf 1007659)) (node (lf 8117540287063797563540) (lf 9298113875234985246772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1080995317913796782) (lf 1130537658029604902) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 990895282651873420) (lf 1135014318951071772) (lf 7969876235535350530084) (lf 990895282651873420)) (node (lf 680003) (lf 864776895597117468) (lf 680003) (lf 680003)) (node (lf 761931) (lf 1080969472141819968) (lf 761931) (lf 761931)) (node (lf 1007731) (lf 114358336749576) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13355901063) (lf 3522861) (lf 7969669057857863204878) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 1008911880586788928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 8855446048566051340318) (lf 5302231115) (lf 5302231115)) (node (lf 1925349) (lf 1130481580922486792) (lf 1925349) (lf 1925349))) (node (node (lf 149538950201352) (lf 3473751) (lf 6789140490831622602772) (lf 149538950201352)) (node (lf 31339772698647) (lf 116556688949315) (lf 31339772698647) (lf 31339772698647)) (node (lf 7584096337) (lf 7822284274044454305838) (lf 7584096337) (lf 7584096337)) (node (lf 15638257865) (lf 1130511268676403222) (lf 15638257865) (lf 15638257865))) (node (node (lf 1253401) (lf 864780748853870616) (lf 135252279214136) (lf 1253401)) (node (lf 2056347) (lf 864774699795087384) (lf 2056347) (lf 2056347)) (node (lf 119311441748167) (lf 109963377180726) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175194349) (lf 1130534361507938372) (lf 16175194349) (lf 16175194349))) (node (node (lf 319523) (lf 86866653634590) (lf 8781587019075087368230) (lf 319523)) (node (lf 8412670172896167502018) (lf 918820094346887196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1728715) (lf 13422805064) (lf 1728715) (lf 1728715)) (node (lf 8523849825) (lf 7969876220142187741192) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 9076770936559321677832) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 107213927071788) (lf 8560262128882793775160) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 7084324430306089467934) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101304989) (lf 1135019264740130892) (lf 15101304989) (lf 15101304989))) (node (node (lf 11476787339) (lf 3473723) (lf 8781388847497343172622) (lf 11476787339)) (node (lf 1581229) (lf 1080973874818842696) (lf 1581229) (lf 1581229)) (node (lf 130306155323595) (lf 864785691690139692) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693605) (lf 1130484879725854732) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108257235091) (lf 3342691) (lf 6789140491931134230550) (lf 117108257235091)) (node (lf 35737953558581) (lf 16912449603) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972369477) (lf 963865986225324078) (lf 48933972369477) (lf 48933972369477)) (node (lf 110016824868412175078228012) (lf 13288824902) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 119307280490633) (lf 783715955829489692) (lf 135253889826896) (lf 119307280490633)) (node (lf 16980091053) (lf 10201579544) (lf 16980091053) (lf 16980091053)) (node (lf 1777753) (lf 138550679928886) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781798452) (lf 1130537662458789992) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 9076473701182937939980) (lf 9463472261)) (node (lf 1908921) (lf 1135002771931029550) (lf 9076870048736472842308) (lf 1908921)) (node (lf 99135164195684672269221896) (lf 98966650126366) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6375989279) (lf 138546921832526) (lf 6375989279) (lf 6375989279))) (node (node (lf 918820095354028164) (lf 3227975) (lf 8560181040999756775438) (lf 918820095354028164)) (node (lf 31339638579237) (lf 1080976068271767619) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 1008900880974069804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986815079) (lf 1130494775464869902) (lf 7986815079) (lf 7986815079))) (node (node (lf 7822230220957885309060) (lf 3309941) (lf 101166076067876) (lf 7822230220957885309060)) (node (lf 12953526425) (lf 711652309242986520) (lf 12953526425) (lf 12953526425)) (node (lf 117112149942421) (lf 8265042163909842763828) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298240007367613317292) (lf 16509788278) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1269899) (lf 954848888547205148) (lf 7231871364596804927524) (lf 1269899)) (node (lf 12819292335) (lf 8264925057125391384604) (lf 12819292335) (lf 12819292335)) (node (lf 123709622509769) (lf 1135012667535769664) (lf 123709622509769) (lf 123709622509769)) (node (lf 13798700558169410289718) (lf 8781289765007005958152) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764852231) (lf 3309861) (lf 8707836057283482812428) (lf 4764852231)) (node (lf 11068316684945203691532) (lf 954863182198366262) (lf 8781623070961850581072) (lf 11068316684945203691532)) (node (lf 128106595131529) (lf 9298077834343338311710) (lf 128106595131529) (lf 128106595131529)) (node (lf 123709958095056) (lf 9298240000213807661152) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 95667109314694) (lf 3490127) (lf 90169885884436) (lf 95667109314694)) (node (lf 134702591025301) (lf 1597518) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843434573) (lf 138550008840236) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577781959) (lf 1130512368053829652) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615582834823) (lf 3473791) (lf 129753513033766) (lf 100615582834823)) (node (lf 1548459) (lf 95667712540696) (lf 1548459) (lf 1548459)) (node (lf 1761367) (lf 123157382692916) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 1130517868027969592) (lf 1974385) (lf 1974385))) (node (node (lf 10551816850382935736334) (lf 783715955963707422) (lf 9076680879959936892964) (lf 10551816850382935736334)) (node (lf 1728707) (lf 105563585773596) (lf 1728707) (lf 1728707)) (node (lf 778315) (lf 112163608428616) (lf 778315) (lf 778315)) (node (lf 2072701) (lf 130851011411976) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1677795335) (lf 3506479) (lf 91268994875406) (lf 1677795335)) (node (lf 61026049777679) (lf 12885426211) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 131951999451166) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925351) (lf 16845438984) (lf 1925351) (lf 1925351))) (node (node (lf 82814444134824463330082835) (lf 3277145) (lf 8707800032884510294036) (lf 82814444134824463330082835)) (node (lf 34638307581975) (lf 14362894422) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353741) (lf 9298023799943902789678) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080992019110461640) (lf 1130533258909286422) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 31337759301641) (lf 918841536568459288) (lf 127556503011396) (lf 31337759301641)) (node (lf 4362575917) (lf 918817892102406168) (lf 4362575917) (lf 4362575917)) (node (lf 135804250415303) (lf 9298077847537477845046) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175177961) (lf 1130522267014070342) (lf 16175177961) (lf 16175177961))) (node (node (lf 1400995) (lf 1008895937332641822) (lf 8707908129171172032550) (lf 1400995)) (node (lf 8412670172895966150788) (lf 1134992876326469660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1663131) (lf 112158642389068) (lf 1663131) (lf 1663131)) (node (lf 8523620417) (lf 7674737322161552801800) (lf 8523620417) (lf 8523620417)))))))
set_option maxRecDepth 524288 in
private def p35078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20603b808081c7252c41d408187b6164436f841280a31aac1fb400780aa015c02c8053010201fc07687b901c6461c842910d22ae0a2c02886bb000d0ca634d8206800f08cc8c58007000208a4117914322d21a6c194405180a208cc8c581fd000e0004117822722d208a4187914323261a6c35f83298dde248c492880d101e216444c82070652095412e83c7231a1e0415340e380aa015c029805107b61d44777906d220e0a2c37180e308264bd432383c103dd1d461ed80ed00ae014c028875111fe421c8ac88610dc6202497a48ff8ea201fc040805700a60144430892d22c21b6c47f930d08824552496c0510dc608cc97a892d061e422c84790930efa1afc986875708821c0c84192df21192186430907f051e4582430c28d0516423a3a8c3db01da0204052805700a6014400380010ea2421c8ac8f23051608cc97a9197061608a435e916b228a1a6c43086ef22f6248c40688590412081c15e82c905960974874919d233204040268553027a1ad499792d70f651d4602b805300a21d449878b67046624b4845530fa63e45725b3c28b0466422a3a8c3db0f7201fc040805700a601443a8930f20fe23fc0719155088210340b4815d16cd4c3e02886e3268624b697a86e307b62026071816908251d4635e807f0102015c029805104f24d1447f930f08824c3499686df22be459438087610d2a1bcc4908809125a1fc43a8534585161b8c0289343a61a11048418861045241f29a0c54d0b9d4c6e3be87588a9f15fc208453d8a7a153c30040098012000498d533f85720de299ec2b106254cee026813aa6734c9444b5337929a2482999d27d17e602b45db5311820205c2985c92f11311ee602a805700a60144178930b0f7241b4883828b25e94c2e17880ed0102015c02c805300a2001c0009187210a455c14581fd044e19d433f86bb0dba1b5c114918f2316450c34d88610dde4c2c491880d10b2081c12a825d266646323dcc0ed00fe020402b805300a20f6c99b91591e1641fc78687b901c6037c0f4800f014223fc8aa8441261a103433a858707f6129c30048ff80a24c848ad931f22ba0f6c98891610db6104c2c888ff0d7e45923dcd33700ae0144076915900a641fc990915b263e457403f808104f20a3c8b09311261e1104986932d0dbe457c3dc9164a6430f6c990531180a24c7c8ae86bd07b623fc20986750cfe1b7c8b293110902123c430915f227a1e04138873891ff014498f915d0d32157c2c891652622120424786ef11fe457a99bc2f101da014c02892f5266e0a2c843533780a20bc497a86e300ae014c99b930f08824c3299bc2f100a24bd40408053051a0a2c1198229211e422c430907ca66b1444300533389521e0439c44af8d6212bc1fb5331888a4c72997c6b1095e0ffa996c4a926571e04282493fa6521bba409c813127d3b2e7678ecb0c014ca6992892292331ae402783fa8f731b1400480070d2a1d8438086ef1242202448c892d0ce61ee43a85327921a22da992c94f10b14c8e3c587caa6431604224840c91ff24943c0880f0a0e23fc32485b4a63f112c98ec6d526194bce02582e30275218635e8699000e000497986ef015a24a41038815902a2182051c1bf01454c6e34c86ef25b60faa96fc48f25bd4c6649788fea62f0f6c206530d87b6103a980c3db2619212e980884aa62b133c94cc81910a1237694c88dca6271c0c3a953118d7e4b7a987d08305164552986c6e3081d4c2e8bc92f522a94c260fe8226a60f04040b5530589f6196a943c61f250d4c0e1ce81d4a603256c48752ff8262048c014412b823e04ac01441d58c4a075297ec6210aad4bee36f92f987b6104a97bc3db0dc6104a973c1b925cd4bd60fe86e3044d4bce35e92dea5cb06e497248d992b6236241ac92f106924ae4a2892a911b186c25b481d903a2232978c61d25df0e6c976c7d90fd94bae4a788b491e3256c47852d5a5aa23c2974c82f1221206640c88dc90df254c43748f9922e23e240bc81711e94b860dc92e0a5cf18a4972c39303ad4a263149288a5c7221c4a58842a5c318ac96b52df8012000434c83e925bb1bbc96dc8b5129e248a96cc1bb037e037296bc3a103ad4b564ad8882a5a71b4c37f52d18cea1f1a967c6810d0e1d4a966c6750cee1d4a965c6d90f8d4b2618d836d05214b1e0ff820106f14b16431894d11654b0e23e8600a5831f641cf87330fdd4afe03780dca54f0e9495352bd903220b407a4841915220be4a988409037206c41752bb85aa22a4442c95311094ae61ee83df0c014ade1c5861725054ad6285856ea5671c4413252b1856209341cb8378a55f06c430b81c6a55b04340c752ab8732049c93d52a983ae074c1cc813aa54f0aac18152a5825a06ba951c1bb02b607ba950c6a90dfd4a7e35a83fca53b215c3adc94d10c51d663ac867f0eb50386070801701c522be40e88ae91032074440529b9012246433952999262257a43ec93110f921e64ad8878a52f04040145295837607c2949c5110ab125464a98950a523229c947c95b10954a364b08853922e214a4acc95b12b14a2e3398921129a2462944c1b901764a1e1ce81d6a50b206c4235283836202a40e4928181ea49fe4208953105549f605480ab197107560dc812903a949ee0dc81d4a4f3024c0d744e789ce49de70a84dd1c69139e27384ef1bf5) (ReplayFast.packedGroup 6 0x18a439f53a98dbe4ea2a2bc91111cf254c47353d387a21a649e9537980ae1bbc9bc944aa8ab21041e4544987a65122084d30f0c02042428d538d85161f3297bc07925ed15462a8938ca8a707dc13f821a87d70f441f554518d2e1bbaa27c1f7043950860fb86c3284150463839410a89b0e6c1bc53ef83ee50bc13f93ee844f01d40fe830f044d512e0178187010951262b1840691eb23d44a58904a88f027430054458d2e4e4aa21c06f02e1501e3c586b5280d51063f08e68a6f34de4412543f81fa05f40a745858b161612227c077089d14ee29d8600a87b0f6c03b859108214ed603093b4a8771b54207c3db00da103aa04c0570d9a5022a1cc185059a253617c92a326d9209e4a68826a86f007c07254358a9217429f9c6ab27e550ce9b68787128321ac3d088a512814fce2a593f29137256c44d8358a8031b54a0054318f161f12a13c563284d50be36384cb0809509e1e986cf284e50b617b93f4a857067c47ec041012916ce45d894d11fa16caa14c3db0daa114c2075409a6da1e1c2aec7bf281221aa2adc55b0bce1572a0dc06528350ff61ec83fca84f4f8c20354258c4a074aa11c6770ead20de4a68836a8430bdc10e541387b20124a09541f85be15343d7541d85b60b5c1bc541b8d964f8c9b6c1f726d950662af8662a77b03f40a7444f8daa0f6c22793bca82f09e406f541587a60c049e593f527c74f8c461541389660fea258c4b109461802a00c6ab280116162c286008a9f0f6c369844f0a9d5046144826b013e094aa07c1630359503602c86caa8171e3c1bc5409914a25224a7c7f11b41246e4a7891b0ce522de3a38e6a9027204c45b4943929a250aa03c55305be1ebaa02c1f700ae4db6366936ca8071c0c39c5401888a1bfa9ffc3d100660faa9fec7030ead4c460cb93108ee71dcc3688756a7e70f649f953fb8b1a18029adc82f109922d69ad88b4a7f300cc9a753f783ee1b34180821ca7e701349f953f583ee1b3c10e53f388b60ff29f8c6cf03ee0f4c96586630d0e157c3aa840704f24fbe46193e304351b2e1e986cb0ac2101a9f6c9270ddd24a6494886aa7830bdc16692a327814fae006801d0d6a15241fe42738d860bdc9e0935927b909a6139826906f14fa6006801927cf15349f2c2df02754f8e4868868a7c317c425a53df84ea12cc06053dd8d2a1bba9edc6d90f9e15f6343875c8af315f42bc8600a7b31bbc9ebd34912414e2e13981cd27154d3e1e886a10a460faa2cdc3db088e4d3a2ccc5990bde166a980c07926014f562888596a7a714941f553d18d6a15249a8529f87b24a7a9e7c055029e000c04253cd86024f02494c8a512521baa9e5c6cb0ad2101a9e4d39300b24f1e49393c5810a208e486882286331b7c0368410862f0c5c1b28318a78700fc37052df83ea4b7a9e0c1f7276d4efe0fb82f9043a4d6437853bd8b0210429ddc011001a05aa9dcc00d02d94d860fb821b26c202129dbc6c300c20872205c3db08154ed60fb80fd02f60bdc10e814f2767219c41cc92f10710bbe039840e85d70bbc1ae82eaa76318649d7c6430cb54eb60ae86470b2d4eae09486250ab14ea62bf840aa74f13ec9cd53a588ae1aac37f417382e6438c0c3916c82e706140c590ea82df05cc00c816ea7473f047f082d11f9d4e869d090eb22da05ec88853a1a742438c0c190dca74306240be9108a73f040409a539d8f3a30129cdc6190f67171432d47ad8f6619e43d6473f803e02cc954473b8e7e19dc39d53998c3a140432f539792ae21ce4988872a72b074c08092a890ef22c443b53938d821bba9c8c24905094e3e35c8212a71b14fc300538b813202f29c4c78b0f554e1e3c586b50f5507c61b0835b0c8a07c29c2c3d90d72084c0908133005202cc1ff5383877e0c429c0c10102d94df6275937ca6ff233c4a988daa6fb03443a390c6a6f713ac27b84f31bf14de64528928a6ef1384707420783ea00d412e8206a6eb040409d47cd8132037a3e4c09901b51b8604c80c08cc71f2434087cc844f1b8411346618cc61794330496392c6228e1ac88b11145224e4a58892a6e70f6435a83ff0c4a154c93d5371861a16520ebc1b903ad24e64a78938a6df026406e424f83fe093c014536d85f208729b5c01b0d214da6367840587a610129b3c3d300ca101a9b2c85d127b24bc49e536385620de29b0c75b103d4d7e08485790a354d761b0860090b321649adc94f10414d663ad8920a6af22ec4a6881ea6ab006400f80dca6a73da41648eea91d3252c474535187b211749a7c04307f94d3634887db0f2218029a5c3d107d140d601a803d20694d264a688baa68f07d4103534580d202529a1c6d10dfd4c3e3ed930ea65f0f4434c842d07d14c3e3c68600a5bf0b2434d803904114b5e34c84310ddd4a8e1938863129a22528b0c7a70fd53c8e08081369ddf11dc3038492818f057432381f28187030c00780c696cf13c407a492d87824a8a47fc62107da12da44cc1b3075e050c0f1449b83660ecc06981e483df06ec0f74495892a175c24d48618c7606cc0a281e1107715bc407c817109d203672e87f51cc9202e63e87f518ed20264048dd31b9a1fd46e84809901239843fc8e5e90131ff44018e668fdb189c3f6413f8fb21fac3f6878b0d5e1a4209cc139002204fa3dcc04d07f11d46005880d1015104e04e84a10181)) (q (ReplayFast.packedGroup 6 0x4d2c24080c08ea309fc02e81f7228a1d44a3d934912421bbc34b869923ba477c87cd49323b51d468ea90f907a21a6401d86ef1246032e0658750a3d321a43ad88c3124251ec8ea91cb8d321bba8ded0fd287216dc8a4823d0116024c0488415228a472c8e391bd09861b04a3d8de126920bc44908171003e4f7c9b091cca39710548a291cb2382130c02f86c1080a4d248f451cba916472a9b0c6950ede1bb28e5c08b012610548a291eb05e2472c0b851eb80ba513c3ad91e99242478e3b886f0a39701740488415228a007c9ef91cb05e20be48a1947b129a4d2449086f127ba1d7c8f5936123d1472e02e821d289e1a5443491e3118651ea87ec23d0b6e022c049841508a2111c87e91bd2396471402e8699290604040b8949b85e20872a41d1cb0d86520a87ed0fd2291479630d84b4a1fb44f402e90fd23ae1a644a9808123c943f6361805d22821a64a4c943f12a60bc40b88101010243f2a4cc6990439525e1788170a92b06248a345b7846216da5bcc03716f1524e3c59462a9231a841f55485828e101a2dbc5b720f9509e2a583fc8b6f516ca1385b7228a08f4882914309865212a47c35b0635509e1209426a91b17c432f548b8d861b3c8f05489a796137c9975485a27e521489e5319872649ea460c3bd03d516d646093190b69521e1e081eaa90b0bdc6f0547da8fa450aa41d1c521ee472ca1f91c899d7342c0a48ceaa9031b4ca185427a28a516ca135127856e042a890c62903a5447e2ab85f7096d1bce892911f2242449c88e869900ba254a378c6f30cca1bc2a3fc64503d951f68a38563220951de2a9929ea8b701b498b544588fa028a964c3bf259150e6a1c91448b6f45142db803f287341f40749040a8134b6c9e545b78b6e5022a16d3cb0d3200ec49192eb07d5502611e913ea7c71b0420253cb8d321bb26f1c6db082137869b493e327e916de8a2824100d24f2c2db4b7989164cba2dbd42d00d24c5c8a3907d2286130c2db8de116f206242d390df2812378aa16c069262e509a9e4d3c926d14efe35883fa8b6f4efc0bb8195228e41f48a4914321be017c360943f080a45049a485b7124213dc37853bf80d21044a1e93950db641f48a4913d22a2453402e93bea84f45242109142a6874b349a15415a59e518aa04c101270205c49f8c3c127df191494a53e78c3e074a9e5c19b01294f26462886b04354efe3b492b2a72b1b8c20853858daa10422dbc6c1080a23049a49319124216dc9c9851d0d260ff29b0c6d927e1042695c8108a5671b0c9df52a980ae4d82953c42927914a0e0dc9394a2c307ec9c24eef83724aa24adc38925050fa61e883e892a71b0ca2d494d8d8e4fba4a5c0571299251e0329426928b0e2c959493787b251da49ac1a127cd24ce212944492630be4a04492f80ae50e248fc065282924761e993ca922f0194a16432983ea0ca248ac7d922c1243626e8eee838f06c40e341df8366077a0f2c1b303c91f8e3e987e2841307d410441c9836207220e5c1b10395070e0d881c2838b06c40e248b1863e4a9a0f3c1b303cd078e0d981e283c306cc0f0421f83ee087a10bc1f7042d101e1e98406843707dc10d421983ee08623f9c7d50fe503fe45880fe90ab22c442a48499162212241ec8b1107920c6458883091db245c48a48df922e23b246ac91711bd229648b88d4904b2294412400b921a002a461c90d1185234e49888d2919724c4465482d926220b2482c94b1209221e4a58886913b254c44e481192a62042467c953119d241e4ad8906913f256c44f488f92b6223a485c92f128d238e4a288e28f1324dc3c4490792661e22482c9350f1119ce48f86729207247433945e39216178a480c9050bc5228648385e2913f24042f1489d9206178a1acc8a106b120ce44f8358902322741ac40ff906603fa005c811001551ee367806509861012a12c1b9284951e636d840aa85f017ca1753e983424fa29d8c5b927614fd603293f486330f6c18c540d884e5032177c3db05dd4e3e0fd938e840f1a7c103535f87be4d7a9b4c06526d140d601c9034818f06ec06347ed8fb21fb224dc63f09351ee61ec87b8a64301dc99044af87b212ba028c3d900a14a1e0dc9286821706f4085425383fe094a23fc3dd08fd07460dc81d083a706e40e941d983720762109c1fb04250fe61ec83f887ff0f641ff47098fba1c223f5c7d90fd51fa63ec87e88fcf1f643f3441187b6104215dc2010575146e1ef851a83db06ec0f641f3837607ca0f5c1bb03d51fbe3ec87ee87f70f641fd43f787b20fdaa1ec6df287950460ff9410a5eb01e497a491987b22462960c627258151de25583faa8eb0db41b38312a8d714442c9545d82a600a2a1fc43128b9087636181f728b208729f2c10127c94ede223930c9213178c1ac946b12114ece03081f7287e4ecc9db53d388624f4a206c3db0abe1032a39c01f017951c6036946f8db64c32a36c6bf28b24f3299bc45107b615fc18c48638d82218c99b9392a8271ac4a0952b1877e4ac2423c84706b251ae48b88a0a8d30af409d54679222194a435c8a510d522ee2f3859290c707dc1e988631176087420382f10abe05c2a32c47d09750fa601b80ad07d1518e36c87c4a8c34d64376545f82e2007c06f545d80764b5c96d93d291eb178c47a856ea8b74db4a2cd3590ddd4f5e9eb86ec8e7f) (q (ReplayFast.packedGroup 6 0x8bc148465b8c86170432d554f8c3a4bb2aa6c3951fcd552e1ca92eca51b19041db87bb251955261c7833b079d551e09381d091030a1444084d2a96f1abca5b87388f231e4428d5545871e0f3a946c1490fe64a340f35543850a5506429887eaa7f0e3c7f354e18c325382a9ec393079d072e43a9285039554ee1248264aa731c6430987e2aa6f0e8497654fd8e52104ca7e553587420752438c26505aa221c438552f90de2214a97434d869a0b52a99c477092d54c6321865eaa5f09941a982d4aa5b1abca01552b8a9a1742111c223270554761cf951caa53082c17255278be212eaa92c6b107f9548e30e87eaaa43187c943927b008a02c408d80289127224c427551f8b821982a8ec61d2a09546e35a83faaa33187c93d55178a2a042aa8ac84911dd544e970862b04ea4bb2a88c12705d1543e10582e6aa1b14442ca550b8c86170432e550988ee134aa83c5050cc1541639792ecaa074a6426955018c8a24b24b1c7d50f760aac4b14c2d876a0edc61654ff8dbe102a2b3c0d30c7e1f543a784d311b6238440c889d10aa257c0f385670fe553f698787aea9f718fc0a48403262a079aa7cc7bb1ca953de08881c6a9eb19fc37f54f38a221552a78c13324f553be38c8c14a9db23a4295496392c61fca29cc5390c0153ae31e84030f76168c285856aa9d3187c98c54e78556226aa70c64329c153969ec8490a9c7537c24954e18b721972440c88111c1537e469884491f323e44b054dd8dbe103aa6dc47f0c01255e4ab88d3092d4efe2ac8555009a4efaa6cc819099d535e30f92e4a9ab187c0eb512980ee4c5a7f3c3b9066a0f3a5b3c0ad019a07945b38fc9905a21427e3d1291f9201940318fc69f9344a47f380611f9144a602a805700b244a29abc057084e1b3c0429357080d534e0ca9380a9a34d841658834a37b04040cc80452379533e022813d0372073c300529780de4a5aa66c6cf043551363d787a905625132a1bc06f286e05d2003c0070109532e361805721f2513c15583ad2993204443d8284a98f01cca3753d3805e512c45a93d2a92314a4a4854c590322282a61c6b908aa24daa60c823297f249ca5ec6c30ddd52ee36192d68ef71dec3ac54b98abe102aa5bc6870f5d52d614f8212a9672e5ca58cb9d0fea2e7aa57c89b10da09928e6c02f08664732a56c44307f951b635c946c8ef31de49d250fb8d4a43eaa55c64725291e3e3c782baa95301141ec855300520ffc059813ca94f23cc2b554a580920fe2a13c443284d528e34b94a1805e527e0c292a68b1b163497c549d8d72013c1ff549780660212a49c75f0de1522e082851aa9071a1c33b87ae879b0f341bc42dd82020b7409d54778b02110c9ca546d809e0ff2a34c57b0aee180208cc11904114fb641193eca89309fc87c5161a2c202f2a1cc441126d50a60bc8084a843152c3dc51e18d7a1da426091e0a82f1aac22b8936a8130134a3b4937809224da9fdc49727b3234c45051eb8d5647aa998c07926614d861659360a7af01dc98e53c38d4a4d2a97dc6d525f54d863518208a6730ac418a4835a6720c9a08cc83502314c8e364821aa5f7112c17751eb888a0fea8f4c19b268947869eb8404a3bf23149a551dd80ce026484e51db80760b2410451d980c20bdca2751d791d224028ead1c31245474e2f28596a3a319d498651cf8bde196a40ac03d0d4a473416488b9102a08228e6c52507d547262c393fa86570b2496f9339065516ce84d85630b65471e36191c5a5be1a6c49f51c3a64a08228e0c06d285146fe2408504906b20d442e51bd8a9a04ea892c1270732448e314927aa23b00f434d86ed12464bac992934b268e120412a93c2a1fb0a3c3e650fb807a0fac104851d28d143e6361821a912320444488302897f015ca2544b9897217a425f50a18eb642749fa801f292d427636780650eb6505c10d4547a8122de229dc5470a75426e031944884db09b45b4c70716d120ce4398832a133227448850978aca1efa84ac55307fd2da604d825280b708c402d48c5a5b61ba2365c489265d16d636585610b691d4630e87e68de70c140b845b780c25082065c6db25f1016e120805a812318642ab405ba292024411e85b7082a016c84a909700c21b0ca1082f710d2230c10e84150d2e1a64850909927a2111c84e94492135016e04885b7228a44f411e80cb00b608f48e286990d86022c20a86ef28da24848e9934928f64bec8e3405b8d86016c049841528420bdc434875b11862484a3d86f30ea21144a4c91d48de705040c192d70de60c5c8ef856516d11d46a4c91d68de71bbc37886970d321da487c91dc8197016c11e8415088e117406591c72392130c48f947b129a37848e99349239e0bc436c892112664c8c8e840cb8d860bdc8f54091a0fa16dc20a91450122449488e80cb224651ec9a48921082a478a065c23d0116105422392fb0de5024611e85b70116024c0488415228a50e487e91bd0ea247848e191d907a6130c02f947b03ee522c6f088bd118a0bc44358171043603ec08090fb0076032a3a8d1450ea247048df84c300be43de36084050d324f623a8d14529161d448e391c5098651ec34c8de1117a4d2417892eb124205c49e5801f02021dbc87b91cd007609d48ed475180ba45143a8817105e247a4a27475180ba451407d810123d2086c9b68750a3b7) (ReplayFast.packedGroup 6 0x8c06e567982ca07bab3bc0cd18ed59d623e9658a84719d4a1140d781ae00a2b39c711196959c625e8455097559be1598028acdb126c1d99542acd709241c586130e3202b4b1b8875114a59246dc5669905e58eaae3d27d181917fe2f685ff2b8e12eab31d27b2cc6075ab33c3a9019e5852b32c3a9074a3102b2fc3a72cbd598e02280c0acc3075c93d80450dc1597e1d28ceea6ef318c9bb9086acbb03340f24e019802581470047cb8cf219d43e5565b9256216a9bbd3771c5d318e6318d0d019e30ca631c0cd01a2318ab2cc1ef252a01bc06f5657a5220f22b2ac04907fd594e00f81709b9b37346dc84eb1b5a141c0558275209559461f684b4ac9f033c31f81e4ac9b04cc0ec56218c4a5882b25c0ad2c931384a9956378e3258dab23c0ad01e94a76104929d289d557e2e4955eac8b18ec0f25643819a050c0ef5641914e0f22b1fc8552c1953c61cc94f0ac7b052431d81e2ac77185ca0156398406098ab1bc0ad04c958d64528874ac670e6493d560f81a238caa7dc3af29f52d9e1d98b66a9531ad4a545161809e45829aec62726b9580620d9600abd71084af555bf8d8656faac6c1b92b19120e2eb8482ab3f015cacf558f806a563a9e9c43127a5478621091e0a93310c4a4c50f7883643da39fc00f0e7d099e35a8266abdb18bcb0755a58d2e5692ae5c6a32bd9560602c95caaa271374ac042fd8c760bf21a3c627068d54461cc9510aa1f0e7ca8954f7870e53da003c02d000d51261cb950e897f10f425f53df80ae5122379c1070de5241e02493de81ff06d407f47d78fae241a482c7d712091e263eb8788a78305ec9e0563187121caab04c38d2c114e36038938ca78700f49e154cd80ca53329fcc43327f1524601d94908b1b1b6c2c654d380d2534aa9cc38b2a7153c631294f0a84f0134a13547780ee51da9d4c3db27514e2e022938a923b018c48e562f877a4fbab16c39303a9040e16c8102a12b1ad484a554f872a553ab15c62b2ae14e5603c9394a71f013c9c7535d8fb212a424e935d25d958a61de95748e57185439556278c2a515439556258c8a171c32e562383ae059c0605621a4f6075c04c92feac3f183c089838d038d58761109382ac37186c27f8658ac330dfc1e4528b8e264a2a133c3f70c52099ab0bc6112805581630a9604aa430e74a90483b9076078ab0ac1e51f9203dab09c63b028a078ab08c6450cbd583e2d092b4ac1b11dc30685e2ac17056c1e08310ac13185c0e450778ac241dab03c62903ad1cce39987ecac0b02ac0e45603874a09241e4835905e60a02b00c0330d324a9c3608699272600cc491892125d64d241f585a52b5557fe31f931503c10d261a58349114123de31b850b11ee15b2afec0310d364a9a081c1030f1d43e602b90f8abf74bac99290faa12b013484a543b88be50eaafcc03d0d4a0faaafbc069020206540b855f5828a051c62255f38e0657c636d8752abdf3a840738ebaabdb0b4410455af8d6256baaf5c06523c157a6006930cabcf08dc1745461a8c2086aaf2c2f704394f2603293c8929b01944a655e3807a1a949a3536b803a4daaad3c4572b4d4f168ed8185278a217a9e4c6cf2791476e35291daabc3215c41b814eabbf045410455dd8d324d2aaedc4412b4d576622084a91231575e3f88e5aa7fb1ddc9fe55d58ed638d29fec6dd051a4ff2ae9c163035133ae13f84cb19d630baae8c77f0d4e1ce2ae7c5532b51046635182d10231216642c92deab5b1ad4ad655cda53a4d1aae5c41d0809572614780e0ab8f17fc0dc85ed037e030c05e80490969571636487690a8f10b42a355c38b96170420555c18c820792adfc6950dd956f645483c8ab7721cc45653578302158c9ab55a18d62010c22c95a0ab27564c78b4e978156033c74b55b9888e531a3b9c7030ee556de36084210a8d56b622a95acab6b3c5c20e8f1ea9eb1a9ca7a8738ab0b012cac255b38abe56aaad8c823124e472aad7c455095256b62a483f6ab57016420355a985c604f2ad3c6b12b41569635f86eeab471ac422a95a189520feaacfc18b0109567633f873cab37359caccc7f91ad1565e3b086eaab1f563c1035595889251baac9cf1f08363caaac8c48f086a4d2aac7c85f1046001a3bcc6d10ef14ef602a8179277952be99289230dd50bf60a281e0850709243ea8265295e21b44ac88790fe60bf414149158c460e6c48a472b815e0722391c7230e561a42ac6c62501420264300836303ad562e30594f682cf4b84022955682cb05940b38028ab1318cc3ea81b10c162272ac3c5110b76155aac2c2e32ad5560e1ec83dd0969560630395328f4b1ca439086908f471e8c3d28690a5171c5c386928aaaff0f04323816903dd55f634086750f5d55ee3059402aaf30f040ad81eaaaef191c0ae81ec91ef133c40c88f6aaeb191c0ae81ee868f1cb425e42678d6a50241fe80b903b1098e133834704c5500e1c480a903911dd63ba9402a5174a2c37655738e0a11faab8c3a10fd555be28585a50a5d255e30989572a7154de3159536aaaf18acaab556d86fe54eaab5c6b704255566315955889071784241852caad304a4a1255478732551aab3c70b25d9559639684b4aac7142c44f556184420c5aaafc1290aad55760b081acaab7187c9555559824e555e1d0927aaaab0e8497084ad0fd9554e3a78284aaa3)))) (q (q (ReplayFast.packedGroup 6 0x4b843e4878126ed5bb61e08312adab3994b5f87f91cc55afe6318dcead3701dc0b85691876a03443a7863d09c211dc4405397871609949cb87e2ad1701fc041821c98c707cc1cc96e518f207cc1cc96e518c62e0c1528d2319aa092472e96fd1c5d591e12496fcac1f1384b2356038c761694b6a4837819a20dcb2e435990a60d62aa9c9610fe55446a8883652a914e2e5b483789c033f240774d25808204da0f9c1f3181907e6313872d0fdd07ce69181f9073607cc48a87e90fd61c2c31396ed071202a41248e01055f5a1c1324203adfa2fea0fccc0d1cc61f4c0fc8d25074e0e040d881f32dda02a4124963b2d160abc44d88450ff21f84154887320aa554c12f820305d64e2cb079090a55f0c8c1e441f983622e0c15e96031ba233ec652838d015258ec95781f8ad1f01bc0b55603ac06398a157c389107e21b40e182af04bd554e1c482e705d2080c0869552ac07348c1c781b103e61f4c1c696ed01520924b1d883f108a21cc12f820305ce0aa415896ff1135554eb7d81c2855f0434b4d41f383e63032142d6ab1b9d07ce14287a703e60af469196ed2d1e02a41c481b11c8a585c0fcc1f91cc90a160f98b832aa65a44b5f8e6501520e240d882bd03f258ec73141f9876a1f54124883f108a20bc9428879113620b443988a9050a0a040fc80ef04ca097c3a6874900ae1a7c018820910ae1d6ca2782af2c0629e494d56bf83e65a440688db91c661fe4718569199f6349669287f91a4d554e6528cd70ff23362733cdb91cc30ed4068955283e730340f987a71706348cb528cd5054a5afc124883f10f2202a607c4892785202e7328e5d076a1d1414241f3981e202a0b4c64702d207ca63dc6df0f8d303e1de954490175a445c196b1054a202c6078c7b1cce397c06695c1251e3982b48c38f17065a441e756ff875a0ed46cc56fd8e8e59b2b64c4e112b538061c496171c01398641496c901e9202eb7e96b11016398460887f51815398612480a92c7620fc422928f10e659744a28e60adfb335c66c87f519a55beeb43825eaddb2e0c66a569187725a42b58c3b3076a31f2607ccd70152303a131c84510e6098ab48ccef1a4e0ec46928d2718665a4441f928f18c657025c1d6b12a1e2e0ab75c8e70a5d5a8e270944981a203d2960c2df2aad2e0e60682932d6224545c14dcd814259625c1cdcd2d620e04b5192c12dd62e0c41788a92dda512415896fa9b9b0a7cb5896a325825bf43978dccadfb5ac4b5183970fd15bb619796faad475ac41cb82930e665bb4b7e831d065e5a8ab7ed6ed0542397460696b10f4e1e54b75820b072e0e045c18845108620bc41688e911525bec15882e5021a2e547078e450c2a02ac279956f01ea394cabf8c62adf759f4b2f83c89077142c31d883aadf349fc07c56ef8c225bba5c1c3811706184470056f78c56555c16f87ee97070e0470081c72c0a044c5c156f58c564b8413a87eeade70ebcb0a56f18c220e04b77c113038d5bb614f8dceadd70a7c0018dce8447057c11156e9822655bab73c6830d121d4ab72c3bd079d5b8eaf78e7c8dbb1b743aa56e186ca0f3ab6fc0ab03895b762f880b101455b6e1c696048323064442756d981c241b2b6bc74f211d4abe0688db8a1470e34957506fa1460bec83756d58a1620eab68c2b1062106460718190ad8b034484956b583de01bc94a56b3807e0252b58ce632d6a373c151880cad531b4c3e356a78a361802b26d6b51b9d58e60348170aa8700440b85365882a1bba95ac5a5256949f6312964ca073190444c4cc7821a5b425d9c0cf0c7e585244bd3650f41000eb538002912b21cc42848378e8a550a38bcd232cba31e2001c33d1cca5aa414d800282970e6cb574003ada62eccb5a839b1cca0eac0bb82bd122a5abc0618c0d2d62331cb1c8845109a22a417888732d660c9c44b8895264a20dc15882f1122a0e6c3ec83ab02ee0af46918e0f19aa391493e965d049255b463c825f0e161c5c0dd815b07821fa410496c5212a000400183e7029640e2b1cc39b2d5e24545d996b1198e4a1443d88a903621f546918cd51b2e5a94b014cc7905e2ecc663963897670e041bf8bb2ada7399415096a8ada302940e156cfa8aa070ab66c15d03515b2e96c8ebaad9313ac71856c789d65b0ab62c2e506f2080c123825ead87593c06792bcad4f049cb5395571cc556eeadd956cad834d6cb0256bd84060b9ab1cc82f2d7a0e04b02886f07365ac465a87a7015258e2663c10d025a071c0e186110152331ab5fd6171c895af631386232d6158e63f782eb0e1658e2b51d6a318195aee0559280ad470e04b2f83c9115220bcb5156b989d603d2b5bc0cf205d5ad6b538e62ad670f24b0c838117655ac61c08e012c0a585c65a56af8e5a1fb2b56c3812c095aae73296a98ffa3972b53c7f91cc95a960688e2ead473034b028e0ead4306740f7569f8752593ab4ec16108121662b4dc20305d55a66100966ead2f1794a93565d8c825972a2ec15928b959deb3b8d20ad2b2ea40668bbea57b4af4428569381ea206e40d8874ad23322cb1d8bbead1f38bc0688d2281b30ecc0f240d781b2035ab46c0cd07665912b45c0a92c765a26ab6968790e62112b42c22704891f263e4800d0dc15a0e94a80992cb15a063d482e8acff04840978028acfb365c1918b94ac97184c38c964aacf7) (ReplayFast.packedGroup 6 0x3ac7d657659096078abb1d087205e03b47dd4ba5815a02a45d2575780c257925c8d757172616845c85681ad023722bb0c6810a355d7e0668a30aebb0e640dc966fa58e59bc1bc575b8d0219d43d457598d924ed2702c6090c0e181470256818b42370a16cc2e90f160b64b4057578b4e16b472157558c5e15aaba9c5a71b91594e00b965292af1c641c58956aea30064006813cae9f1a3433d87ae84c702bc38982632c615d361d583a918f91cae05787130e5554b6b15952d2a6d5d2e18e83ceae9305146319612832305140c8574782520762ba2c1d50f5d5d0e35b87aaa78b00cc9e257418ece423ab9fc691002a084ab9ec06f02d95a3eb99968eae7743543b690d6ae731d9c3b190d2ae6f02dc09281d09707003c5c15735801e003406e5733803e006406d4303875e0c0a2bec63d01a215f2b3bd557023659dcabc5731836206cc5d456fb8c520494b7d561d82aa58724b1c24912c5551619c9544acf3191cb3c572f81565be4b02415187620542b96c0cd2c2959761da965c98030444600572ba5324b8ab93c0a525c15aae1be82d484075aac10156fb8172074ab58c37d06fe3242b3bc16701ad59d613a82a6a69b5c24b594d958dbe4d32101d6fb040535762f896749a4309241c28810901b118ca15457d8e9e4b8a1acc6810af9080e4069727050a080c14f82991aba39941ac8d231a4231e26aec3a11cbd206e40d82649a4320dc1248cd499a70c8416a4c77801e007c09d4359800635746ca82ab0faa000c6698d212cee357463b838504925ac4ae081b306b15ca63ac86e4ae4f080c406938b1b9d59ceaab816702754e2ea9b962b07421f640dc83bd2dca4b84aab833302060a6414f938a9cbf0ee419983ce9c1b21bc40882c504c1335e7068e1119ae1c4c72f4e0d9c1a1c3cb394e0d9c1a334a399c39f0e655b06b60964eae4b0c7cb2b5721873e0de2b8ad27f2d455c1e35a87aeadff18dc9714e67870e399cb8f56d3a6b65a32b64c0210036036ab5ec01f0032037aa73c3ad29cd35166e78d451b2d5a962268094ad2b5c546cb56878d0a1a2c3a955c7803e004405f5285803e02fa406c80d1cc5054631c95c6829b1d14946400582a200140a64203a50a080cb698dce98030454600484190825c7a971c47709c2134a942c29f0405399e08b92e29b330adc18a4d618e5a1f9a6a2c31f1abd339e1d283ab1b310d1e1ec83dd2e0e0d1a419d6c712b603d41a785d7105220ac46c886f09a61d8c132425f819e0bf2101c20304be0a6c14242c18f161f1a141c6152c91097e14c820399aa348c60682830406000c1608d5f1a8a092412f88331ba62134b2e42c19a8a000c61e825f189d080e152828304060a0c00182c1187a357467382491ac220de1d9883685830b046908283186602a469383b72d8e343238bc6d50d210b0612482832d6220cc4268716850733546068d231cce0a0c6a282c104bf092441988a901520e240d883c904be4a143ea8e6485830a0c1248d45106621ec1604e678006357a419c0a9105e5a542ec940284bf02a41c481b12806070c2ec825e8583399c6e94169878205a212fc2c9058220cc12f5285870a5c826a2c3a7076a374a677c0d12d911caea9d96870e550a0e1418cd490171e2cabe87c685070a9460696bd2e4a0a0cb7f8cef0762349a141c80b0505174e42381c285070e540018d5d1ac2339c69887451a8a092405483890362099414188750ba64a14a01480b9a4602a4b528e6504921f54b4a887b10155c96b9296bc9a8b1c2c38987ed1a895c961de8333072a0f3ab4ac389036220bc437881103860b0e161825e98170884964420397522efcb4a82490406302ab7dc2a51b9d2da65b48842ad7b398cb7d96bcac3b0adcb0e5723874a5862b7dd6fb1cc5258e1d687450c72258ab90c83f108a226c4398352adf7335414c82a51a460924b7d435386a60afc12f4287850e51d20efc3b303bd5c7e1c38611022e071ab1ec0410269224e1d7963c857719d43d54107820e0aea181c1490c760c0c44981e2ae3b1aa43d552e3a5c60b52b8dc021002602fab8cc39b25820f3ab8bcd971cca5c563dd8e52ae234d6cb184003ae22000c14257138956459a001c29b00055c4614c8002abcf579c1765543ae12550c060570f86fe0992b86d36f00e6019c236570b801a04dab84c017001a0302b83c023002a02f23d3c39b0f4e188c3f755c1876e5702b82c8412c3159f6b3e8dce9c1b1c64706570384a202cca2256f38c7e033c27596f2ae03038c42756fb981a3974b7d963b2d0e25129cbc711272d4bf61f692fcadab019c9b756bf8d661cdaae3c7bb0fe552be022804705d54cd631093349707003406f400380062e0cb6a96bf054e08bc11f823d046e5c04970875f07362e0c15e96af2b8e410c8278fad295e4102b80d6bf17060a9cb6a800307364b04b5780c2a5834b04b1556fd801e5962b7dccd501523032b6ad6bf2c9952be361869b006252bc10456bf8672000ab5ece650ff2373a28cc5190c01077e947887903be0a040a0821506214dde086818c98c7213c5b4c0e3031d1f263ca96bc8e2f1c5c73242d985ca1adc17441f3906203e2001cb8318c60a9cb6a96bf000607ccb1595370fb22e0c1cc81b92d5e1f24aab92e102ce348c16c8b690dc20de41e0967d2d4a42023e4c1f307325b54b5795371706)) (q (ReplayFast.packedGroup 6 0x39ee35f86eb12421d6c73d94051df23d5273dce7b00ae254a73dcef305f6366a48ec6bf0ebe250473d8f531de63d5434a8ef90dde24849a4891d1d193be62148e8d8f2e3d2a73dc75f12821afc02b936d0eb624840158f011dfe4f7421487971df125063ee87d9128100ae02b936d0eb6248443488230d7e05fc4a582bd1cf6254c042800727ba1a4c015821304e209bc7584e7b82fe252c15e805726da21a44118ef7082a10f4214891f0b3a1e5c7bb946d2fc6152477493c11f4d1e5e3ee95f08b3b1ed42f985f90b3a3db4a36851d0a9615243cb491f9efe3dc47cb86db2fad1ace11d82391d1a3a0473d86c30d663c0c6c88e910db63a1c48f85692fda10947454f03a79a1d6c49088671216018417c86c304724acc37584150cce1a6434b87bf1d0a3a4c2b2946d0a923a2a6c8c7dd0fb21d7c3b08e8f128309c4b5f46b3a79a1d6c49086c304721f743ed81fb2fae3a1434c97cd0dd63a1c3af83db0d221acc74787610ea63a423e3c23b06e20dac18882390fb636443e38c7b1d291f1e1ed87dd0bfa1f6c1bb85f30bd607ec3e38f511de63d6402a817f0dbe3654beb87cf0d6e3d242bf8f571dee3d3c7c088208f8f015c3e386bb0dbe3e8478285b702fe21a43ad882312423bdc7bd8f03082a10f4a368f9b0a9615244a04ef7886a525a3e3c05707b61f743ed81fb2fae1a4434986b71dee3e4c7e387cf0afe1f1a7e3d5e51e091f1e3ed85f30bf21f1c2cb4f939dee1f6c77e8fa11ee63e7c0bf87cf006602142bf88211f263e0697593f89def1f6c77b8fa11ee61f3c219857f1f253bde3ed843d086a3dec7b8857f0f9d364611d837106d60c4411c87db1dee5f5c7c097e72fca5f4c6c887cf2faa157c7e38429086a3db27e3c2392fda3a1a7c0cfc70fb63e043e38e949f034f3c7c097dca79f1f6c3e38f049f030bdc0bf93cf122e16dc7c053cf8fb6219c434883910464f3c042855f00661f3c7bd57dd8fb65f7277bc2391f8e08ec1b8836b06221aec77b8f511d023bcc7a58f5908521b647aa97eb103e4d24a0c8406afd705fc2148007010a3a9c019802f04de3d2476d95851eae1a5ca2891e112423d349a494c321363d3a77bc6bb04723f1c11d8ef70db23e8474a8f051f1210a42db817f10d21d6c41189211e07001c04294511d6e00bc7d5826f2b0a3bb277bc2391f8e08ec1b8836b06221b94bf582f71cf63bf43318ef9085219d435d87db0be61f642fc855f0b2a101c45e88c325d6249ca288f030f52152428e8ef70d324ffabf5c6bb047608e42f985f9289e219c43488391046230c331855f0b2a5fbc7c08ef91d0e4ed40bf8edf279e105421a97eb1ed95fbe11c8407082a5fb42148efd2fa64ed4a36854b1dc95fb620a82391d1a39ec20d93b51d0a39e4bf5c54b28d9565e34a9596afd31f646b98d9f0ff23682bf3ce951f1210747bd57e59d023d2c20e8f489da73d1c77a8f5d123e3daa6c8cd911d163dfc20e8f709b23364474284271ed9364620c84331d0d34be2ca866292833bb49e08faa8f2f5f543cb8ef31e963b6c7ab82fb0ad20b34697479785f21e5c7818ed31df21a5c166878712824fd23cbc5b710ce242c3cb85691f0e4f0476f479785f21f649da8d911a5e1efc3cb8eeaafc71ae4a1357e19b360c8c6ea57df8b0244a2beec7c71eb15f6e36f85910f9d5f6633a87c4afaf1f743ed81fb07b21ae434857d58d821b0c7a557d39f023dcc20e8e8cafa30e543f557cf8d6a4a4abe6c69908364e4abe5c39303a15f263b2870104ba1c72a30c6c328c1554e32083b509361d3c429955296d3044c5b496eeac8f034cb2357c78c8a0ef40f7458b8b1653fa335c66b0f414a8e95193f4af8b019c04a53678d9e4d9abe1c6c725355f061659234908321041e4471f8e021c7abdfc6432a195c2e00c970aaf7b0e3cbc583ceaf770714bdcd2e90ca55ede1ca87e8af6b1814317956f2f67515c3295679877a59e2bd8c61f03b14a4e30c85b925255ebe851935b03c55eb6a7b935b2c255eae1ca96aeaf531b5420557a7876e079ab7ac39f2de95b7e30a96deaa230ceca88555f8c4a557a39fc1b90e7d587619b961caf4b0e4cb7256258c325892ae5c0392b95562e1c3958a8b1b01dc2c657a380624512431c06510c5428603790a0aa5f0e14a974567876e159abc8c5812f215e867fb842d20315e7e173940905c95e761c481c8af370d6c18a57998dbe1f3abcbc6330c6a18bc63a57958a920ba2bc9c3a92c25036606680d8af2301dc208578f802e003405e565589665952bbed77b1fee5df480c578d8cea1042bc5c36506b60b9abc4c01f00220302bc3c48f20955e160828136af0718ac3f7527d873249f2bc0c43524591e9e39787a6acff59fc93d577f87020722bbdd77b24721074926577d88364002bbdc429086a4892a57d4af0dc15de648c83f70f721ad417557778c564b8404c9622aeeb1aac1fe56f787365bdabb9c7bb1b915dc61c0837f176d5a9e1dc83bb25e92fae30586070c0a2faab13c3892c4d0ad672d85a11c9d0ace1598371056a5a9ab4cc3992d320ba417381fb2cfd56760fd81fd04892e8e0558ba28a8b19d4ace40db801e003406d45398a8a14e2bb7c8b52b3d5db6920925b08524032bb5d13f04ba45c2bb4c6b107ed59563589654aecf42048b580e920895d8ebb197672096039c7eb576781d2) (q (ReplayFast.packedGroup 6 0x3d5448e8f570d2e47847a68455298651b4753854b005a527c76d47c78f7a1674beb86b91e2600143ed87d90f8e1b642c183272fae1aec1b18371123e579c9c782a104e209bc494892f126205dc0c2892501da3a7a498c42900b20214954881f10464d24493936928a21d1cadf8fa4925f00b40178e9e92533e9ca518ee8924b10a44a6892528a2248449390a110463ae474c8185000d24967c78eeb1f4a11540c2876116f5247e21497d70d761ae402781010332152c1ff946d08aa247c7c68f8f129a1a5c761806f10c5247e214891f124251447d3876901da56fc75a84b31f49247e3ad934927ea4da4a3d82f1098205c40378ece8f8f16743de842900b21004beb86bb0dce3c4c002836306e21b943e3891f1f565144490875b2692086c20382790abe4c6c3ac8f91054251ec9c78ed105d20664850491f8d7224763ed87d9064d1f1e214805912a64acc34a86970ebe25043ac8fa505264e3cac282bd1dce06144a547bd8b3a1ae411c8f130fb61f6474087bd064e0194beb823906c60dc474986970f8e51b428e854b1cf2579c166938f054209c4747891d28663a5248ec7d90db23a446c887e11ac91f1e032841508aa254c7448e952bd61b6474847bd80ca08e4beb86bb1d161094a0d8e950db23a446c886f112421d6c9a493f5080e0bc4a0c4667809e573a2cec6b907b208e478987dd0bfa0ddc2f9836b0bd60dc40fd859d1d023a1c6ca83131d2a0be433347499d2a3a4c34b87871b3629846d086eb0536248c67887491235199ebeb86db1d2217cc35c81fb07b217ac3ee85fd06ee36544a78e948b3b5f5c3ec86670b3a3e0c13889410a8a1e042598f7d01da3ab22cec6671e261f1cbeb86b907c20f643ee85fd06ee17cc2f587d903f636543de891d04e22504aec938f0a8a0a9415e84b30cb2167448f8f9b1f221944b26459d8b3a03b4753491f80ae252c04192b2923b3d4c8da8f9500ae10f495947bd8be61ae40fd83d90bd61f742fe83771b2a0d8c1b897e3088651b42a495e7271e09c47a987bd2369199e78987c7000a247c03b86672fae1b6c2f986b903f60f642f587dd0bfa0ddc6ca80770d2a1aec492891d1e19249634a97d70d763d647d48f9b00ae10f40c593dd28c2249c13f88231da212fc0038eed12523ada48fc6951e261f1cbeb86bb000a3d2c02b891d1f121b647c2891f1242249c3ad8823289e4f7c1788ec100de24947bf843d031612fc0038edf1d5a24a6137809922c124962c18662923f5f5c35d8695123a3e2436c95971f09247649494048f8f5f5c1f0875f12821f1c7a58f8300ae1a543b08f850db23e244a98415087a51b448f854b0a923b7c4978f868f8f5f5c35c83d90fba17f41bb85f30bd607ec6ca86db0f8e3ea43b091b48f8f5f5c36d83e10f8e3e8c7aa869500ae254c20a843d28da247cbf185491dd224bc7d347c78d720f843b087690b3a3e2ca029439088221a4758946d104600b43598f952fc615243decee7125e3e92359c43d2b3d199e2c08443262d10362c882d98dbe1f12002c2390fb60dac1b88311047600147418f471ec63bd402b86c30cce3dac35982d91eb61034493879710463d7477b86df03021f3c2bf8f60881b1f6c9e5875f12824b2c2068f648f2f1b0c02b8921124e1d6c9a4882327ea101c0a38ef685b308e4741823b1ec61acc36180570fba17f41bb85f30bd607ec1ec86b92fae365436c8f5d1ece0b6449089270eb64d2441193f5080e426c9f181471ec213040038f5f29863aa216cd7d70db23d9c2f981fb07b217ac3ee85fd06ee1ae46ca8f5d009e08e4741823b1ec61acc3ed87d90f2e3da416c820b2e851e5e3618697126657ac3768f611ebe1d84ad18f6485b34e3c2f981fb07b217ac3ee85fd06ee1ae46ca8f5d06c61f641b895851dba00bc9ab8f610a920b62359c43508523d6c7ae86df2fad199e11c80051d063d1c02b8ef504763d8c1b18371279a21a43ad88231242199c3598415087a10d42148f611eb63d74bf1938f2f2a51b2359d5a51ed2561476e802f2851199e11d80051ec63d1c77a93cd0eb6248436182391d060a841388f650cce10a47ae87972b2e3d9a333c6951e8e3bd49e6875b12421ed43618ed30dda1e5c206c7611ecd083601686952b2100ae247934a800b08ec11c87dd0fb607ec3e387b50d6600ac7a88efd00ae0be4366940502fe219c43488391046199c7b98033010a1054be983db12960af420687bd041a001434847bdaad6084c7cf8675297224c2206c00d00963b9420693b48ccf08ec7a8940510d2208c433883902fe0be43da97d7000a4e3c15e894a864f15243d4400584760a8413782931d5e001c20a80e71d8e5ca4070807303b64c5c2af800480571f1c1b8836b062200ac19389410cce3bcc7a982fb0ec2366a333c3270d7e1acca02875b1242565c4a08f30864f1afc359875f05420c9c37886eb087610d421486670d2a167417c940510ce242c3f887bc8b3b3d347a48f4b2bb23d4a193c921124a249c3ad930b10465014779805505f605fc1938ef7057a4e3c7a4402b8f8e1acc1b8836b062200ac15082a50b3a3bcc17d97e88b3b00ac48e86bf00ae5014959875b082a10ec21e84350852248448f86eb0d26167415e894b02fe3c043be8efa8b3b1f743ed81fb0b3a4e3cb9f86db1eed00ae48e89411cf61a5477f802b1ea5) (ReplayFast.packedGroup 6 0x2ba43fe8a72929b0f6c1ec917d231210747ec494b8f061bfa4a0c01d2cf524c63a1919a925f186cac149298d0619ec37f47d18fa20f6c1ec89291fe6107c7fa4929885610647ff47d188661f42492c2b1072e54a248fc8272db5247606795c092370f0c0f748278156538a06ac82701a9241658485c515e523d642188e90a59231624691808fbb3a9495c47d187b60f6421c842724451f1e9b580de85e710d434c82f28f7b2de421688c48f4319d433f87388e3b015438e474b8eb64d24a42944e8e931a6c376471d806205fc042469d8c8a1972293c3932c4100ae34e802a8a4b14948868565232514962b185612235148e29290e50a4643ca292c5270a4a460a38bc5572a361562375cad313fe034c51d46d9807a0faa35bc61d2fa11ace3b694408ce749dc72e45fd8316252a2cec05728c1151613c90f88a1f4d3c96d92d6898f1c3c3888cb8881b0a3c3ac405f80be130c9f1402b806e00aa203c50b23ae55ba202c1830b650bce4918921124e4bac9a4882305e50dde6fb8df50ff23692179c6c100664ffc10795ab2b024d2c285863708ee183447a402f80b200bc0c2808485bb0b743a3874f1be50b766f487451bc90b6603c9594843f1c043b0871c842307dc3c383010ce621ac10f420f80aa05fc77b420d80661b2a002c229046e0012105c04b05b906de49186f0836b1f6c63d40ff8d3210d49ff409790920712002c00504763cb2027c7dd0fb60f6c38b40059e26001411c836b06e2013c0da8e811d0a1b0c34c80971d0e03fc000805d1cee02041898e9505f206dca5e86eb082a3644a638e90836f08e474a86990d8607dc3ed87d912462484975875b1286086413c81b70abe16043df8e8b0f0e10c4a1f8e9307d639e435b86d8836f01dc34c823906c617ac97c86db1d2236440db8e8922524c843e681d701be10543a4800f003e594c1f581af0a3a56a20dbc2390a8e4cbc73a8481008f011c13786e081ff08e404b8e870d861f6c07f89210eb64db4a278e9505e25f6a07fc239012e3a1c03b86990d8652ec745858101fe3a544a986eb082a36446f18e9081ff1f6c16c409784725f3434c841b00ca254c74a83d10d8607dc73881410fa2248c490892725d61d6c9a4821b289e101c9f1827905e20bcc2af863727b63a444a684c70e9639dc48d806f0f9a42742878e75012e00dc00583eb26961834b06890101fe524448241b5809e3c4c00281410fa2082c1e986c100b210a478d80330d325804be690f71246248449392eb0eb64d249ff934b080e183428584770c6e06d448088170ade501478641b5836a06dc73981f70015082e0278f13000a07ec1058f491eda015c10694050eb62484107843b087a3dbc9908f70841f1b0c95993dd0ebe25047ba420d9eda1f6c7bd84050b221b7ca1e86930f9e1054a4d420b9e26001434c84350416083410792eb12461bbca5e97d501023d62107c0051e26082c10684350d3208444118927297a083a108c0051e26082c1068435042215141bb8f5729223b6a1bbc4350d321f6c02b821d1dee0bc40c287c71dbe160cbcc42118d3200cc21a93ff0a3a0014789820b041a07ec0258101041e015c359821d1dee0bc40bb813b04223c843ee85fd06ee17cc2f583db2d3636542c08f9a841f1f6c7a5840d1eb1083621a869906d60dc43da86bf06261bbc491892125d61d6ca028f4b1eae01dc9fc94911e9e3b6c2c08101033205c2105c4350d3200cc3ee87db0fb21adc2ce86bf0dde248c490892725d61d6c41193ff2696501428e84810f62083c10582e30e7a3b6c7a98185041a021475380530dc23afa2cec6b7086a1a643ee85fd0fb60ddc2f985eb0fb207ec2ce83db0d22365435d86ef1246249c975882327fe151436cc51d05c61ec22cec4350d321f6c3ec8f4b297a248c97593ff0a3a1ea22a2cf591dda015c0c28ef6880b1f742fe83770be617ac7bd8f6d07b63652027cf130b3a1ef420287a1000a013c08084290db21514016891d0d2a1a5c7cc8fa5123e567a48ec02d08524a9c0bb818b10c6039c0378ec48f43013c2a9891c8a8b1e84beb87d90d2a1a5c75a8fa504de12cc2a247a19e261b9c2ce87bd080a013c36c842900b21004beb86bb000a254c10e94bd05e224843ad93490436101c9b480d10abe198c3728eb71da201bc87e46d988520164beb8f4f0f4200b4753826f271e56147ab8697126624849a4940d1eb21b647aa942f23c23afc7a684ab295d1e867a7818b0f424a9c13886972b0a3d5a027c42900b2013c7a78edb005e512c3d0891f904625044939492809f1f1c214805908025f5c35d86e70472013c2388925254e02149548695103e208c13c9349124e4da4378875f0e8e1d6448f4925885200bc4978ee31dc2504ca0d8ee71dda1a5436c95eb1dd1013e3e384292fae1aec0278925005e24bc771826f0956506c3708eed1d721b644a68ee8924b10a402c92a7010a4aa434a881f10464d2449393690de21d1c13c875f2636247e4a08fa2923b1ae43ed87d90f511f1e0c581851dc51e867a78f5303161a5495344058b3a1ef421480590d723c4c00287db0fb21f1c48e8405064e3d5a202d7d70db23d6435d86b9009e17f42f5869728a21e1c491892112724d2420287a107fe51b422a8f4d09863afc147806f0f9a1d643bb84ba8f4314742a587a1059a3b6a48ec0590d72))))) (q (q (q (ReplayFast.packedGroup 6 0x25feb5096e4865b0ee41964969a2ca46e413f90928fbb0e24b77432d865a4ce23e7c3b72c251bce37983788ed7007400a846301291b1e829914d04ba46c2346d049228609748c640e5854a03945848b170ff62c9a341c4cb210d19ee3c0873681cb039430e896881cb1b1c321867b12d20f7c3e783330d061a343e2868907b61f748cf9193237203943b584c1053a2b623e7c6c70c8625a41ca83df0d061a341e783bb07721f3c3ee80e5804e00740ba86832612008c072868907b6446c8c991b9212633ac8b246c78cbe19ee4b486b7072a1f6423286890cf60f6c34683d90caa4ae41b483cf047e507c7998f171daa3c7cac98f2b0d8e1d9ca16851d1dc525a61528a0a9283250434483db230e4214262918e92831a244a084c30982423a4a0d0870d12132c8cd47dd94c62c9c3dd8afe8d131a2434196e71dc21f743ef89408fbb2c843ee96e7125f1ddca9b47dd9dca2c24b7387dd09fe1ddc49749419282267454849418ff22a12482c99d15091f76b7387dd0d121a0c77047dd9dca2c2423283db004e00743ee8905136a185c3088ac7156e0f7c2e385b90b8a05b44f9897f15762a540a28ab108064432482c7dd1dca2c2423283db004e007430986150c1a275c4e083df0b8e16e42e2816d12d227144d7910d080626ea3eeca851dca2c2400a8023017e24144a087dd159602ac4ee49419586138456f490592823b945848465120a172c56184ed154924164c58ee514362b0c1c084ed2c0a20fc42188e9120a2a92241c50b0226120a482c1b10faa2c24232859f0b7e241457f81130c72142c241c483113d286e4da84e1137525060118015017e3b9458487f90fba3b9458496e7128226d456380a92a3a286a4a0cee516125b9c05580ad12811f76232904b0cae195475087dc9dcb3b947744eedacae5e4a775c0ab13db16b44f64ee9950a3b9e3ff8b269dcb1a24341875d053a5b9a771c3392e9d3b8614e875c9dbf0cecb72448b891612248284edb8156044c8194ed38c62194a768d62b0a9a555a767c5c11fce198a765d17b2f0e466210cd4bd26b2086275ac3db07b23ad2395c3890e553b1e95e81e49d5b182c7564b6987022da2762d7b92e3d3b0e19191089d8342643294ebf8806133275cc8cf2a252b46568814513010d1e39983469d6f0e7c9764eb5ab6a39f2759c60b12b53ac639695369d5b194c974958a9097212c3294ea9865a0f3a753c3b32e593a7e3d594f10f513a6631583a12a6e3a36b578e8c9d2f0e7c39787e89d2b0e7ca824e91874e0f221eec62707b93a3639796229d175c7ca8a852e9d130924069966c9d0f137ca994e838a4643aa73bc72f2a95365631f81b30a1658fcbc94b2d8e5e54da58cc3a103b10ba61c782e895d310747ed4a998c46155a51bc7d9037218ac95c42e985620cb4174499787720c424b4c969138a05144cb42ed85da06841734a1fa5c6236441f4a11a34e45b4165914693db044cbdd499d964e1fe4590494193ae54744ce43dd87ba0f64ab244659cee1194494c5010cc11cd62fa865c88cb250439a892908ca27b458b43df8c3a1f641ee83df1b2927b65058941125213ec30e86890d0619ec00e83dd07be28443a989ed143e17d41b092d925da1ce473e8a371d96039c7594a1f8d121a0c3a987d90c3a19ec00e83dd07be008c30092e10c8a037454c8743146e26ec5588739143e02ac389905095333f7c82980e7211d28de3a18745146e0a544a74a8b8e8629b6067908e9423250449484fb141627b400e8a6d25b206e40dd8ae91596284474b89dc94db18743ec801d07ba0f7c011860125c22ba4565864513ba037454c8a1093db005401180c12a1e02fa2b3c47709c2159a4d5d2d92dc525061ed83d9125211ac1208734925324a439a47d18c86164a39ace7712821f441ed83d908de11a427d8b2d162e1a2433d873509b201f4341801d004626ac30f865d0ea6253c316864501ba2c643fa89ec93571a2433d8735002a008c05f8e8714da2a2c74189aa9d0f200c56389d701563a16828876d209d2cb63e88b2d162d36560dd8d94965b1f441ec83db08d2187426c846f00fa25044a7865d0c5a191458c87fd15092c66548966714211f463e88aa507b60f64280846892830a944a086450cba1874505ca0b16412a6605596b692832504344867b15322b8eaa7829f0e712a66011801d12820374b7386890cf61cd44f68a0b962e1fd459349ed965a282c58c8ae30e86033cb9d49418cc2186c27d865d13da19144a049ed8fa258bc54c89ec9d0702ac387905095331f4454f8a99019e422cb7397409d0314948884e7b8c86165273bc7d1154939ce1de94aa9ce319145bdc61f0cb91f465bd87d1048239c41ed8e730862462a739c3db07b245e2738c3d9083210948bf4de58c3a4eba6cac6450c0135962f2927a96f72dec6b24d918ad240f26b2c7d1048246825bdcb7b08360f648be4c7b8d9247625bdc3db231127febbd8427087a10cc913494d883210947fc47d1929a27fc20c842707b210947fc84150cf61a0c37f83d9129a27fc21384190fa210943c18ff894e710c480149ff93fe25343e88a7307b60f6421e84330f06489a539c3db07b225343e889ff1fe610c43c1900293ff25341ec83db082a1a0c33d89ff1fe610c437f900293ff25341ec83db082a1a0c33d843d08661bfc913494f95b2) (ReplayFast.packedGroup 6 0x1a6c8f1892325d64c941f4820926c24b7c15e873c8f631cb497089b08e7b1a2c33e8013004a1a3c39e8f0502761ec48794f05803600841f680df21053bfe559831d131607f4100831105e2260433d80ed01521a2c33e81ff1cfe39f41bc89a11e1a1cda33dc31d1dfe19ec7828f0d8efe5672782c0a9014a1a2c33e801b1e021cdc4d092c725b257ba33dc0a90d1619f40ff82011fae39fc73e8379134219ea77fc0a7015202b4345867d0026006c04a8eff1e073c0439b89a12d964b1a77fc41503fa006c01281fb0ebe1bf43c09159228a465c34d86c323be45ec4318447230d26060528013003607ec06480e901ce3bfc781870b1e0a02544c0878122893c163c097629dff02a407480e71dfe1a2c33e81ff04023c041bc89a10e6e3c0e0fe8013003607ec781825d227a3f3c8a2805d012a090423184592292451ca4c914093430e6c1d0839513423b9c19289a69e0707f4009801b1fba457c8cc80950482017423184592356468ca4c91809e031a2c33e81fb0fb23c2439b825d1e613bfe0dd81b91dfb264c06789b693170d6c1dc83bf1dfe03a407382a703fa004c00d81fb0ebe3bf489e8fcf228a090404a87810efa452420a914b1316453277ec25d03fa004c00d81fb1302025477e824493031d7c0fe84150dfa26048af91ab23321a6c344877d236126063af87810eee45648cb898123353bfe1e083bf2d920ee40fe8013003607ec83e907f04ba42341538eff0f021ddcace908b210e423c04a869b2b8a57ac841844721093bfe1dc83bf2d920a9c3bf908c9dfb39fc73e8fdd258e1dfc1dc8ef5877e0a9a559c9cd063a02949708ef5163a0294ab49547063a07f4100960b02ee029c056801b03f6008417894d115663bec7e780e701ba41f2559ca4b0f3a2aca77dc1fd040218a489081d7032a3be61ad83109deb0294aa3867d0d1e4b84ab487b10d1607f410081fb229e09748d9873d0e6e18a4890878103ae46741ad80ed062206547f04ef387723ba61c992c69dcf2594054896c939b27340548a249dcb2a044028b1c89bf137ca844ee384424cf25dcc0ad01562ee2770c94d1fe502fe00b800d017d1bce1de86452d6a5f1cb1781bb0fb20e54aa783cf28221bca76ec7d30c1e227276dc3c327dd287e50f96049db318dc2728ed5880613522b3c1b30acd38a61c9861f29aa38a493d4eb5a52a5ad45484e8bac7200448f44e29af8e2c5cb174d2f81520abcabd49f9aade27e4b094d1b8b42142c32994570a5d005632293ef002a07ba631c3a918c6078a675c39b0fd5303e30881171d152c9e0a2960293f323a442749438062015cae6944e811f4d843c3885712861efa044c08f011200a24a9c69913f24502139c69504e6254c10e910522a20bc403481012bee218c2c8914296431a6402b94c11ded2c5e04c804500292c2694a835b03ad2bfe033942a95e7187432283a124f653540b393ef03de026400a46d980724bac99295df0db12b7e01c86ed285a248c08a91c295b305e44e248b58d4a271445a86d895a301cc98b4acda33e424c0758fe2896f03bc93f81c887df0fbc05c84b69597142c317856c958f033c23b84e12bfd2b0e321946a957718d4bb286528f331a841e895e304121e649454ab78d321af43b0848f23bd1fbe024965507fe1ad43f747058e0a027423f4015802a4a5a293c0150a4d2ac600a9678955b0054b3f4aa7802a5a62552c0152cdd2a7e00a975c953b0054a2e4a95802a59da06bc01501ad2a4600a9620950b0054a904165802a0592095c01502551e9600a87a48e47005439147a3802a1e8a533c01525fd093e00a824e827f005409f4691802a1a42014c0150051298e2178c0e946f0f4cbe14a298d86015c34d80311452513c51b808506424754a5e4a378d364fb2514c6c30d36516250dc2750dc1282e986867f08fd27e603693b68cd71a5c335945093e706642c084430a9617424eec19d08aa56b4a1a84a7093a15e24ebc54b2675274602183f89283250478449c58062015404249bb8202065402095fa933b1af4994959693171a5434449818d361a220dac5f30bf206d4697494f8f5a4e1c2ab49419e260b2c79c4905800a3c223b5ca9d0e222a9a166c0050ed63d0c7a282cd1db11dae9a982cb05a23b722dac059084e16d2344c27f00ba5182193c7db0fb21ad419344cb9a4222a2232c4650996346c3a18d1e89971d3c3a38e5688cb38b468587451c510f7e02083dd80d20f660ca8094868f14442dc855481cb044c0e240c5a2123f440bc90e2804f00449dc40239c3a1ffc6d74015802a0f74584401d8ad2462200ac01d08ca171c013898b002a0f640118af3154a03944e88b27133a1ff458b951d068e03145148ac307c602bc82343dd9dce262a0adc3c102b60cc499c4027804e00721edc8e911a1039600e955b0c3e171c482974f2ae1009e2e58464803b039400e8ee91611007623280e5004e007400a8023120a0f7c1ed86550c8603740b6894113f2253c568951d07ba443c83680c101d240da1edc9050c3a1f64232868907b6007451b92b90cbe0d8478f8f330ed64bb475a87811376171427d92d91302132c75d49bb81ca2ab453387fd153d26060138015026e008c05f89bb159a260476d8ab08d07466c341918693831534b1549b5aaae54acb1549af8bd617cc32f490581ca24124c5c0e51509)) (q (ReplayFast.packedGroup 6 0x7e40c980a70cfa07f400981ff0d1e08040fd802105e20c4c1888205017a3a9482090431d424114a26851d05c215342a49033208e40d435291db10ae217c3ad932727ea0fac824841528790b860538013004207e410280bd1d4207fc347867d1d4a0bc40c9820103fa0c4c1888379289a411482181fb208241341709033059206244c3816324f206bc18c92a320910b8628e82e10aa64e7c8238195007a1a947d684332ede4ffa2ffc2c925be062441a420583fa064c1008205062500260049498840b19f434782050fb23a7a102c1b90cfa004c0ff801b0402008454f837907424e220fcc0130042029c82a80bd1e721dac0608f3703f200840098193014e415405e8f390ed617fc10283bf2d9242443cd975f13cd1e6e58e87618ff22c8a375c9e1019a28ba102c0210026006c5538f3903f6453c8ba8f3703fe080410245ff8042004c00d8aa71e7207ec8a791751e6e07fc10083c1040b0de40e690f30592294a0c9c0a70cfa07f400981ff0d1e080401082f1065e0cdc10280bd018206e40c9879b0f563ce48b186eb2afe0f041bc81cd21e608fc11e91ad1fc21b0c02b944f10ca21a43ad92eb1046248425f91a70bfe4fbc84885cf0a3a22aa2ffc1fd22c61a2c342867d003617fc14d828f25f21cdc8db9191236610a43b095be8dd719f4347832f0f361eac0c9801300420bc40538333066e0814060801b0dd60efc06e81fb229e004c01080bd03fe3ce40dc820106f20734879803904f207f48b180c10d1619f4848805d047e08f414d8217235a3f8439b88650d361b0c8d992eb264a250c4c295df11551baeb649091047a0a9c7f080eb233a13fc77286ea915703ac8ce823f095646b407f91828f37004c01082f1014e0cbc1998337040a02f4060862903721f641d092c7077e1b66976872d054d064e009802105e2029c1978333066e081405e80c103721e540c987d903f30e840fc855b9dea4b1a0c9c7950026008417880a7065e0ccc19b8205017a030431481b90036261c5128b1d14a62a041c5879d0f362bbc0c9855b012a2a8404185b10b5239fc5828afb0a22190c25883468ab7167c1f685550bde14449d38afb0b4e2c120c9c31d03fa22ac20a86d91e52456c11f91a107da156c0c98057043922ae009801b03f6025455080831cfe4e8c0c9c1b9021a07340c980e3258e22ac1d183c88db317144028b04840b0814970867d0d1e1eac82a898703f6410435181fd208608fc11e904f2d163eb2102c1fd208607ec820867d002600943478135206600e44b686d905a2081482a89650f5e045c11f823d209e3eb43618057289e219443492eb104603fc25f90470a92413236cc1fd208607ec820823f047a413c7d6869b0d86015c94e420583fa410c0fd9041040a0b44088811520aa26f411f823d209e3eb43618057030e020ca27904d10ca152436c904692db28544b6811113311dae0dc8ef28e2b0334346c0d113e917fe00d802101bd029e2ff8a25015202b405380a50d1a076cb64871506b60ee44bd80cd0ed642024bdca332c0e267a38ac5ff0d1a076cb648a25015202b405380a50026006c4bd90812ece039c0668fd11466267c38a8efb012925ee2ff868d144a0ccc3b54715815202b4519899f09f61c523b5c1db2d9202940fd823d054e5d8c3c084b90e7b033451e471583720294970873d0e2a17ac77447538c6a190431f8e328d8f1a2c342875d2d9226dc77e89d92dae267a346c5ff144a02a405680a50036008434680df0d8e59649f785e5139a1cf605292e125ca1c5638a8a8d14ee1fdc54347158e2a2ca44028b0e8e2b1ffc3fc8b0a8d8f264c4f78a0d25c24b9c50387f913cd1a361ad83c11326581c4f745ff877e1a2c34281fd03fe006c01085ff01ba0a4414d87528bff0efc51281bb0bfe0a6c052868b0cfa07ec39b96870d8e2c8c33dcadb0e862c4a2ffc0a9014a1f6497092c713b20e544d387fd0536272225cd07d04ba42321f4cfc503063f62053ca25063a02940fe801303fe009410081fb05e202b40548ab313160c4c188867b0e2a029c1f485ff04ba3c241bc873d09fa451425c80ed07da3f3c4bd813708ba3b9ca4a90de8bff029400981ff004a080479883790e7a13f48cc84b901da0fb47ee897b026e117477390ef0312468a1f4c013003602542ff825d1fba03b41f491988bff07ec7e780ed228a0fa63c1959c814f07ec38a8981014e02a4052801303fe006c1008f0106f226841f48095287a1a342ff825d1f9e2614041876a930b2614388898c8bff0c7434281fd03f6452c8af93f510ca4c949b091b3254256721f4c1ff1e0208040fd871506f217fc1f447159e0e097479743e9882a02a405680a503fa006c0fd802113421cf44e38399072625ec1f680810d1a274c12e913d20fa450484e8a4b0e2a22cc1f44a4b931a295c1928a8693a707f400d81fb0042452c846915f2302427445993c2938f27244e98711233213ec40089c68bff3c0405480ad014a07fc10084d90bfe0de439e84b907da25ec4e484eb136d25ee00980250c523bba39ec9b112f60e641c98a4b064a29a22ffc1b90bfe26c233dc2f115660c744c5898103fa080418880a90d1619f400d867b1dfe3c0c009801b012a02a405680a50d161a1433e868f03f6008437e829b0f623c1439e87c720f93c1600d802101be422a39ec415014e) (q (ReplayFast.packedGroup 6 0x28c43ff8a40842f29bc3ff8ae483ff28ec0688ad2803707fc00d80210d16085c06f902e8d1707fc3458685003607ec010872d01be423483e902f04ba1d745168a132dae28720ffc1ff03f60e7c39782768d1f3c2c75d827f1e651a36a9b80bc8cf70804101421981a23aca100c2010d1a29ea100c8070ff62a32012c3872c090026010861d00120e84012951d2d5e588a012c86915020024b1583a108d21a2c34294d704020eec1e5868f04321d5401287a90cf629023d4c68b0d0a1d54b64867b16364df4572468f8cfa1a3caad9744804b1a1433e80130036009427d86ff012a567210bc7a9042d1bae056956c8d8f146ca6d420589e65aecb5641938b825b32084c291054d0096345867d15c500264a088ab2a3a02f4009802503f600240848205129604d40c98341208a438c4b680a92ed602b43d84205aa3a002430e835b25da1e0432f864505360f12084c9411156547405e861d0cfa004c00d802503f60084084894b040a1f9c39687810cbe198432d86450b96171c06e83fb027a5d8c14d87770efe08f402d86c70f8e5d9c3d482c90dd640ba102c8ab017a2504084894b2a3a18743ec867d00261a3c3d785c72c4a197433082050bea14041fd92c70fca006c01080dd0ebe07f40ff81fb0efa1e0c14886c70f52410c8289053208240bc823904f209a09fc02e869f086251824a5c61d0fb2004c0ff801b00420e6c55292ed0bea1e0432f4109aa3a002430e87d90d1600841ad87eb2d5e11fc14d83690036008406f83c528fe55dc32296250211250615288ab91565a1c591867b8036008406e8adb140619ec53648ab915608060dd87d9040122ae540886996461ff458948358ab6204606692bc8f8f07f487090f121da40cc87495c521c91eae3c082768f5302a40558a188e6b0ea477645ed8bda1cd23b5c50b181d1d861978ee28e7b0e94b82963a8e2b16fc33046d9828215b2346c7ff163516ee05481c28b1f18ac58c41938326290c52d832512e516263a780d32519156e31a80d88a9f13f4b284303885a477a100c3bd072a4b1a0b8c1fd00360094100816d2dda05c2175c0cf2d710b863dd830284e718ec0a28c62839b06cc31f81cc8433004c010951d2d5e030210bc999015a26c205ec013004202f4399971a840b1874b0d84ff0e5a549a0fcc60d0acd073623b93fa836f2044ade419383260c8418f8976832725bc1918a44814f13ec330400983fa004c00d820103f6008417880a7032600243ca81f9036e0734188820505ce2a9c175838f017a06548209043012a1a8c20a821704820a9c82782790d86086210bc4150d461d7c37e904f0de208744918001238508160db8a52839b06dc0fc807d00121e540c980a703f60f041df978b14b227843758a2f1c0259720dbc1f900121e540c980a7002600940fd8021057a08140498273017a0304314821705c228440e6835b036e04ec1f694f2839b07ec3ca8941037207f4100831306224b1c2c4858f0c5206e43ca8363039a12c4ac3852315dd0b860fe8013004a08042dd813b036e0d6c18985830621085e0c98025003607e41028093042e0b840b6446983721f641d092c685c308040fe83c106261a1434787c4842f064c00481fb03fa080418893830782085a139d04105964112102c1f9032607f4009801b0402008404a960b01ba064c10081fd001207e4009801b012a582c0fd82051406033c56d4217ad92081439e81fb032600240fe820127065b24102868d13bd081684082cb20f907e60c981fd040207e4188938307720f0443496c912ca2c743b08a8083f307ec0fe8193048a0024053801b05e207e48209043208a3eb435182cb0062082442b885f0eb6208c9fa94052092415c2a7943d209a1054acf41f9832600240fd81fd048a1e54009801b004202f455381f90dfa085c1028a52842f06e43ec83a10ed6156a102cb13144a1a2c33e81fb0e6e2c7438891710596452a0fcc1fb03fa0914342867d0dfe252c14d8aa10d161a1433e868f00421f1c51e8adb09ca034484340098326029c17881f9040a0ee41e083bf001106de0098021017a448c0604009ad920d6c009802105c21b643d4851d0aa61eac20a886901260904153875f036e0024139904f018213f410b846884e710543af81b700ba22ac2348781106a09ca0dbc1fd002600940fd913d22ba4554afd81b6842f1d7c2a9851d002600940fd800900ba22ac8a4917f2bf6219438a821691571a140fd86c3289e1d6c49086ed0e92254a004d0892116420c361800890d307f40fd88aa8f57154c342867d03fa004c34781fb004221a4122896512961eacbb194f1017921a60fe80130036008404a81d512f51ea6b64835b05c21b6433e81fd0026006c34780210f521ebc43483fd12ca0254093897b832a02f481b9043209a411c03094990482413a4b2c6850cfa07f400981fb00420914153894b0efe5d8ca9b80bc90d307f40fd88691157091437e82a690d300840098025012604dc97080c106b621a241ac05d0d360872139c1fd03f644fc89e914920fa452c02e82728db30d6c33e80130d1e00842a687a9106a02f40e786d890d35abc15346d98042004c36c80c0906b1a1433e81fd002600940fd92e1026e067c122976308c2252a170d6c90cfa004c347820103f6008417287ab2aae02f48209045205e40cc16486ea840b) (ReplayFast.packedGroup 6 0x4f042a18fe2805f268407e91930af645dc25f8665235e43d49e885491fc651b4214802f10b245424d0c0fd232615ec8bb84bf0cca46bc87a841508ba11547f1919f005e262e411892723c524fe49f8947897e19948d7869b0d2e45444c591ba927f15ec8bb8665235e43d407e9193097e52847f1804323d103f62bd9177097e19948d790f5088603f48a8822928da45942a491bb27821d5ebef911a81fb12fc221857b22ee19948d790f501fa3f8c02193d1237647a488d93c10a8708c48b240fd81fa15ec8bb8665235e1d5c8b2854314511d5e25f8443260103f62bd9177097e19948d790f50d821b0c35e919322ca46e4221822928ee4e54118828d22a2446c2af8fe325ea4b7c02a817901fa0bc4af0457b8cca46bc4ce85ff21ea08dc8a8823d1fc6015c49f800f001a012482b857b2376572c42b875b0436039c13c80df212515ee49f804920ae08dc8a88757047a3f8c25f90f51e7a3d042bd80ed15b2467c4ee911a8af719948d7869b1042208c99289270af62684376493f846e45443ab823d1fc612fc4d89057127e46ec35a854907fa11544a3493f8cca46bc34d893f21e926c611b91510cca46bc3ab823d1fc61a6c87a89b1237624fe49f95ca936319948d784bf0d6a15241ff84ab131b467c24689868eaf08dc8a885430db708f47f14543882a19948d78215097e015c214843b2326467c2a1800f001a0124aca90570af6215c3ad821b04f2037c4b4457b897e43d4ae58207237656bc8da4543897e3cf47a095db236a15ec12a825d20ae24dc2558675294a5c24209854328d210422bdd5db236a19948d790f50072085425f8f3d1e820ca442b885b0eb624ac10d82790af646e44b4821f131a120433a83fa8af71df436d8757081619dc2bd8952932701b48cf8421232512fe25f9177133e19948d784bf22ee26748d489931fc610f487a869b13624de48b249b1897e269e1179176933b1b0c2ffc22f22c912fe4ce91930cca46bc8d489931fc610f487a84bf22a228a48e285ff22ca1af417891b9051a4bd225fc665235e46a44c98fe3133a464c21e90f50452459436184bf1046249c9ee86f1236a57644d0c771233d267687a91a913263f8c33291af087a1b0402c899d22ee00bc8e2881f104645443ad9349124e4f8c378875f04524594a6682790e8e1d648dc499d8cca46bc87a91a913263f8c4ce899f846e45424cec1872bf9264e8d4823922a2264c33291af21ea08c411e9165238e45da4ccd30122c9264e33291af21ea109421b9193233e56843d891b5237208f48bb899d25bd263622082ee93171524a36498781d6424a332c665130b09047f1498180fa2b32332c665212625ee03e80e720ae505c56646658cca01c48b2811912ed19963328977847645424a3c0ed233d199687a866504664592332c66523264bec164919e8ccb09047f180390d563cf47a082c9233e1e0ca0b845720ae19944a38427235225dc8da820710ae1d6ca6682790a12037c32a800f12a525de22b932c928f015c042958f103e46d484e800f2b4d19960c2859d847e45da08cc2411fc600c4355800d00de01cc88d919326ae46a422d93f327d60ff487a91bb0a3a05e407e8118859312348d782411fc608fc8bb82c9082a108c21c919323524e14a6393f30b02157c8dc90f52eb2446a164c48d235e09047f1823f22ee251c0188057010a208440f93250eb64d249b091bb059243d4a04844523264274a66936901321672164c48d235e08fc8bb82411fc600c402b8947010a207c9a48821264a0b2410486650d3e4aa48da82790efe50048c99369098225da4a3c18b030a46a49f990f48ee71f3482b459d84f2130482b91b92b1e1dcc8da448d891a415c0248099120e46d43b7859d1fc6251c20a8437235208f49e891e915fe26148bb494780ce0124361869b0dda248c49093250eb647748c98447012a08f48bb92df23b226022cec48d20ae026448391b50ede1a6c0648f3b1e7e00c421d95bf0b3a248c4908279264a1d6c194820904b60964a6595eb232601cc3e6448d891a03b47f1448d8d861a6c033848d232610844bd845d2352024c11e9177128e471488d90f50202218a4bdc043012a08f48bb897b23524f448f4942b130b46ec88d93c121e925ee3618947238a2602246c04300ce1b0c34d95b9088e46e404a848d047a46d48bb952512f646a421b91c52eae260687a8195223525ee22385bd15a125de3b991b8902b1a6411e8239046245dc8a891652eae2054a5d911b21ea26ec491497381da4f1482b896f962e43d24b6c5f10bde23fc66392fc92cb003498b496387425e0a4a9c3fb07fa2536253849d0a6e18024a5c60128d219542e6448d891a1a7c103965b2f91086627482188a9f18842a749418b422b2a1f7c62907dd039630880e49157109c4a6421f8d2a087a434c6bd2b2d1f9631a8b668f8f16e4561446988d22bca1a3c619068d082e0cb820a80bf108402f47058c825e9a252c4a50e091ec622694708f530e147064755870a258a346d6532a851a2e1cc8aac85670dbc1594353868a0d4a33dc38b2c6d085e3ec972084031fd45914021a5120a9a00dc3a92e4a224a004c0210012250400d92e10d1a19ec1d0862b1d1907fe18f82ab2d5502f639982a6803702f44a0801b040102f60048b0480370a6c05e89410012006c0ff821701a2)))) (q (q (ReplayFast.packedGroup 6 0x53349fa936726d2092417a821d8a1618dc23b8908841746ec3548255005e46149e184812bf24d243ad823322ca1a940fb83d11e763cfc84981fb0eea46d401582590e1a415cb84931f23261b3ca669367253609f428588a30f1107ee8b291b912d24c8a08cc02f230a4f0c24080ed14c6415c8da80451436261a009c23322ca015c017918501fa4f1487a831d006601f4acf871d010a46a488d81770202113c8c98119233e2b344b9801302e257ec2af88bd26cd046601791850d4a1e0c230811904124d8415e91bb25421534abe411990be4c9c8df93c281fb08cc8b2802f230a00cc20a841d086610bc8c991a9233e1b54227878322364a840bf82f729a246ea017c02f235e04644c2402f805e454408c8fe301fa11648cf81fb2326082c490934900be424c2468542841700bc8a8869b01fa10540fd9393232500be07e81191fc600bc10591bb0aa64254ac282e32512024c09c420b81fa10540fd91930d8204647f1845d2352082c88d909b1186249c499420b82323f8c105822d22c9082e08c8fe301fa00bc0808195041646ec34b8069082a07ec43191928417154c97941fb82323f8ca1d844701fa46ba08cc11922a207ec11d91ae823307ec8d7820b232611149989165043a046498e421da12607ec4bd91ae841708741059164843b00bc0fd91af27e646a4213822b00621aac0268f3d1e824d5c367911b043a467ca0b84572b4e127482b83fd236a154434f820704ba563c42b894302ee1d6c17880e7299a424c13c81e92d1d0876018802f03f646bc9f9821d235108ae018802f03f646bc9f991a90d5601348f583fb2326115c8cf820b22ca08769ab911b01d6424c03782c8841707ec11991ae83f700bc07e841503f6459410e91930d82082c84a91bb04de11548d4822b22a257f4499818b030224848bb911b269201d418595b3262108ae10580fd04de11548d481fb22ca08748c986c1082a0b14115949d00ea45dc28e8405223509be137919e841707ec8b2807d04160b140388acc84df07ec8b280eb212601c4162420b81fa10540178455095612a48d49057236a082c8a8958f02ee0604167911a8417129c25580fd08aa0fb40fd916500fa00bc02682c50456006403a81ad1dde04da0fdc0fd082a00bc36181fb04de208440f932526920b641f682db08aa110425584a92352464c82b91b52136081c88d820b22a10b6e0fd898d133d0b661378823124e03f420a802f212a46ec34b94bc84df015c07e841500fa00bc13791510d3600c4042817705b6115422091a92326060488d8101059e42548dd89331242218c3ad934900de43e4b6293e2859f040402683ed0956129c7778f2284df08dc0fdc0fd082a00bc8bb8a2922a207ec16c82cf20ae09bc9c7958523761a5cbab911b162e2604255949d29e2030a16cc6c301fa1054017881f10461d6c49385b728a2446c8dd8101212a56149448666859f00b420a80ed2b3e0b3a10ec07904390b3e8cf845523510b1610e919301fa0b3c8dc828d045e45dc16291a908aa467c075909301da1dca167c21d23260b3c8d482c5134d0b3e02c80fd005e152c22a919f23c203b434a90572caa46d2162c18b2bfa08a48a8421d83fa03f420a802f088611048d4919f043a46e435e8769045245443a48927104603ac849822f22ee062c38e800722362c5c82b421d934e03f4220919f088646a40fe8415005e062c114828d22a24bd434d803105e253448dd93fd236a1dbcac786f120ae248c49393251046082438e82bd22360404a5440fd805e0134a0491bb0d2e03f410e82c51fc60b3c8a8803126c24c9449183d92a4a46d443491b905b24e4c8c9807928dd0b6621e8429087646a48c982d9233d0f66167915101fa00bca0491bb058a3f8c0189361264a248c42e893d059614742a5866b087a46a2167c2c51fc608740fe802f281246ec07e8697009a51b448c851d0a964c048d49193087a062c36085b3254e2df488d802d023e04b403a9057005202d49c742c5846208760179409237603f434b9165058a152ca369151059e5d5c514911b1fc6065410e42cf805e0b142a5946d22a2459407e940923760b3c7f184290062464c9b089f310ae446c3ad85b6859f459401782c50a9603f40cf821d223616dc4329325059d087602683fd0cfa0404034821d00510b3e01782c5033e152ca369151009a54948da87b9040e415c04a84ab13250b168b2802f01fa01348d482c5087a109421b8fe32326467c03695a10f6246d48dc886912421d6c2db83d922350b1607e86e7005e50248b286c323761a5c02694512eae249c88d8823058a0f747f142c5863a00bc8d4807d031609140038b7d28da415c096826f271d03f68bb899f22ee03f42ff421d809a1ee439f8f2281fb45dc25f802f281246ec34b8f3b1e7e1b0c11e8fe30062015c07e91a9297a08744918921124e4c943ad88230652082410d8085058a0b3c1d682490302224207ec23d1fc6015c36184bf005e013479e8f410342152c3dc9525236a0b6c07e84ab093a129c082810120ae252c88d82072b1e464c3a58856897f00bc79e8f41047a3f8c21e8429087646a48c9919f0342152c07e87b9020a1274253894a85b7467c2468acc81fb01342a589d70f7204dc16d84ab094e075a017c0fd2326268449f911b128e15ec8bb8665235e43d401791bb2942) (ReplayFast.packedGroup 6 0x24014426f80c24fda134d40b0fd509662a785f725f9074e0e881d306b608ae2f281ee84531d3c744420f8c4e3582106c3c925222262105c61f0cb508063bf953683f70e6c3d7401b86fa006a0fbc48b208d07ce05796892c6107a6765848b1189046630c85010f65002608c82a5001105c627f865e80132a04004879a82332c4c10080091639011e1e186452d4239c2017c5110b72165a015ce1f2c0a3072009c5bf275d001e00991af005e461400384351fc607cc0159177000e10540179185002646bc20d919304de10d47f1806d086246a49809165285643d496f88570eb647643ab402b802646bc0179185000e10d436d4007802646bc003919f1316004c01781190056001c239846d233e3f8c075909300e6011c02b91650dc607ea023c013005600bc08c800708da11cc7f1804722ee46148d7820f22361604019919f01d6424c04280ed02ee061482b817112dd011e009802f0232001c8cf91851fc600cc8d781f703d2248c49392eb104657741068b79090246d482b84f3008e2b320f4c013005e07dc8c291cb235d001e0179185002646bc34c800723261b0496e81191fc6001c8c98059005e46140198013235e580436086991e763cfc07f95dd0c1a1bbc87b892105e611dc9a491772b56142c31b8901102e15bc3cb85fe800f00bc8c281191fc600cc0158013235e11248d480070d761b0c35e899d22ca46e48bb828d00f24ff40c592f525f208a48da957f22a2572484980531dee208441192eb264a249caee95e30e261bc2003c02f230a004c8d7869928b200ac22491a9002646bc017918502323f8c019850f2376082c849807304b209a482b800702ee062c0c0818722ee446c87a822b05be08bc080916521f2513c13c82f101be0384988800f03d2161c09d958d273d09a608c8fe3002646bc9c687cd0a8a459212cc02f230a004cad891ae841700ac22491a9002646bc017918502323f8c019850f23761a6410580ff0a3a4fb408c8fe3002646bc017918500a64f4c87a80e71dee415c0bb818b030201148bb93e52235082e00991af005e461434c92dc83fb35940f741fb80aa4be42c0911a823300bc8c28013235e1a640fd91b50232467c3b7848903fa0c0c01e81f283fb004c8d786c30a8507ee0158013235e00bc8c281fb047245440fe91b9046245941058013235e1b0c3bb802f230a00f401582592376143c8d484512326017c206909284b31ddc381802f230a00f400991af0d5e1dc40179185002646bc34c91df0a8e120482b82750e7107f601791850472454400991af0d321af40fe8119233e151c82b911d21261a242a141198056004c8d7802f023246120fec013235e00bc8c2802b0ed207ee8cf811988c620548d4402b855a07f48c981fb005e461408c8fe30066004c8d78923124e4bac41195dd090200ac82b8259233e1b2c07591b52126531c8dc86bd0ed2011e0179185002646bc34c822b008e286c77b9151008a2b7c87a4259805609f482b402b802646bc017918502323f8c019892325d65774240802b16f246d4995919e83fb00bc8c281191fc6004c8d796012f9a46a449192eb01fe147413441fb82323f8c00991af005e461479d8f3f22ee07ec0fe91932c020bccbe641fb84b2467c017918502323f8c0198013235e1a64410881f10464bac3ad89270d9652f437786f1236a459435e875f23721c0c0fd86dc83fb09648cf9177005e461408c8fe30066004c8d7869901d6083c849911b298e46e435e87690dde1ef4491905725d609c48d491cd2b3e43d48b281fd162d09c608c8fe3002646bc01791850b025e449ca868522ca2c5c590818521e9096600991af005e461408c8fe300660ab449192eb2bba120479f8f3b22ee09c48c9932504fa415c01580e7236a424c3c082590f420bba156c02f230a004c8d7869927261bbc137919284fb04647f1802f230a004c8d7803312464bacaee84810a0a12043c082a1236a32bc06187192a6e37d2138d60105e509be00991af0d862662134c6c100b224844939349104656ac77b855f02ee174212cc02f230a095413895e322a1030613480c08457015c2ff41fb802646bc13c828d21f245920fbc013133a46ba08cc543023207ce11c91508233004c8d78119124608aa08cc119232601b40179185007a004c8d78f3d1e824bac99295dd0652120412a825912421d6c13781f3236a1cec3d0841103ee467c5bc9057007e0304061809d2aae073c40a9469235107de10a87b105de424c02e81fa83e7004c8d7802f230a1a6401e932504120ca497595f92bba1b0c0fb807d07a207ca137c013235e00bc8c2803d264a0ca434c820925d657e4aee86c303ee01f41e8826f236a07ce365928b091e1e6428682ad03e61e22137c75f002646bc361802f230a1a643bb87812372467cae2868920ae44748494259802646bc115c02f230a1a64a5e420b805e461400991af0d32230ca5f4119805e461400991af0232230c49397cc82334d9c2af8013235e01949f1802f230a20548d4823d22ee00f4361811910ca1d6c97589212bba52249e58481233e1d7c2824119802646bc9fa85b705e2446c07ec19b1d15004e4c2859d12ee08cc8b28057005e46140198f3b1e7e1a9407e93c521ea004c410881f25d64c943ad9349278657e4af1820926c2183415f82c70232467c10592fb2326)) (q (ReplayFast.packedGroup 6 0xf4c4d689bf12ce020c2d787728bab204444b88e10faa1c743658995076e199c2ea46cb87a20f5c1ea81b101561b2a470c9db11c22caa2eac4810baa26e457088e187a20f5448f48c58eda4632461c6430cba186c56048b586024eca451c083135a044c54d45f78bee2812450c70f29c922660d889b8912f180c32e45d58baa275430a8ac48cfb19f454146f587ae0f4c37a402f8c8600ba413c12b00520fd42ab4723902e15b233ec67d1582209c322872309fe186c32f489180924a7a413c5b315462b742728a05104e2b72431c8cb0f61217e20593170cea00341fd485987f60d1a3bac7b9294a5ec233ec7750cc2217c3ba85b310b239c433e485f90be1dd4330485f90c61dd442f88698c8a204242fc4d9140a0eac42f486390c62c9242cc4d910b1218e3fc8b1e8cfb19f4555471d8c821c7242fc66715b92176504866715c121665078ae7104f0ea4333482195fa20562d489889023187432e467d8cfa276a3dec3f907ee00348e847739fb245f43b991888ccf033c33347758eea2c923d9c2bf294d19f6276867c8f630f441e98083087d1e9633b847e8e471c8c58a47a395e22bf431c87d50b660f441eb83d307aa198c53087bb0ad623cc473889d0a5a06c47bc810d139e52949f3479b8c7a2b3a39fc2f10e7d1e6633180068f2f0fdcbb486b50fcd1e268eb852c8eeb1dd43fc87230b66281458a8aa3163e13b433e89cf2a6e1e0437347758faa167c32087f90f2e1dd43c48af08f2f06cc2cf872307a20f5c1ea860d113e20fc472852b0f2a2c5458f951d2c56289cb1889ce8f1316e44c4876f15f91dd62e38af08ee7010c03680948edf18ec2a7880f2f251da62d98aa28eaf25941fc468b87020c94a2a94f68b6716cc2808b150d161c8e3fe8b248b671984345859f0b8a172c2d98af113120f441eb8611022623d4b7845b38e462c942df85b3163e281457e89cf08d20f04530873f8cc61eec0034723964a1fe434546dd8dba262237ac2bf11e615b236ec61707a20f5c08988f52c3d1b6ea8a96ee8d77185c1e883d70a5a044c4c4468b8d761b6c5418b1f0dea1b7433085bf0b962c9430b81c103622bf44c486390d151b7636e864527362bc238ec63d13ed1c3650782f513b51bd62d98a050de30bd44e746e78c8a187c32f46db95061bbc36e46bb8b66136427d85010db61874373954f0e161bbc4f88a0f0d7627da377c3950c3a0ef4be38645079e19740ce85bf0de51aee3ea863d0dde06c435d46ef8b661bbc31e83d107a60f544e586f50e86183437846ef8c7a0f441e983d505ea4b9450080a50e861bbc24a46f58b6626544df86450b8a1972373c5b307a60f545478a6b14e229f44f487d50c7a1d0c26688db0dce185430689a914ea171473846e7919e0f441ea82bf092606c405292e113511b6e1e883d307aa1b6c5448a8f14d629c437a8a7c8db70f5c1e983d50dce1b6c4f88ac515922afc17a87d30c7a1d0c4d984cd0362185ca6246db87a20f4c1ea870d2c5e1b6c06486150156124c46688d711b22124267863d2db62caa386c3d107a60f545048a01141e1bd6309870f0e8618f4378c4910ddf4dfc26646db85ea1b6c4ed874313951b9e5708ae70fea2b5a36ec5b314091b6e1e883d307aa0bd4b1789d513960324309870f09a24dfc2484697814a4b9233ec3d107aa5ab430a88268ccf0f4c1ea863f262a07922d9cb250b661a5c27d8ac08ccb19041db96130b4a19f22d9c5b31252120432083d307aa19943338add099e238442a95c08d974f6424946bb87ae0f5430a80ab27f51a5e2d986608cd718ec0d983d707aa169476e866a8d230f5c1e987bb0ae91a2e3e983d707aa227c41f961f139d1a1632087f28cfb213c40b854e82672bb40998a508cd723cc2a74667819e2b72332c66509c213ac55f4665955e13cc56b45ff8c364c122fbc63f0c822b9a2eac6170c2626ca2e4c3d307aa033c26745b7a9b222822d9c5cb131216fc2cf8afd164a167631d85978a9e23ec42a87ce8af70f4435b87950a4e0434a7489b32f56272a2b7d4ed1201153e1eb83d3028a15b22a2c7950d6d150e26c86608a6b191ca864531871e4d8a143c2870521149e29885d50a69145628a80d1019a319228acd0f019e30d2286d64d0a1a143e40287ff1cdd1436b268dd90fee376a0dbc3ab0faa09241bf81b6897f02ac40880d8857f0f541eb889c84b30fb42e486210252557c12c911f0a2a144c15f80b301121bd423944a78e4a09c217fc47703ca213442888cf105a206424980f1083a133a10ec21d06420c8c69d421d96ca0c7c5b941f7af165b420f4c1e903ed04de0229285026d00ce36786a5006622d44e28821103e4bac992875b26924f0caf1820927ea5334ad595810c1a0e1412482ab05fe0872246c4a92ed1122e05682492d2619ea244c3a12eed11b63859536889f0924b4844118c2a256a206c2492c9658d433d4405800634fa1eec39d03ad0ca68c7856123490b46168832887b31e1c84b4329912e0822004c009162d02260048088802b002400a430b80123ad217ac0091c510bce004852685b70024558404f8012013a16cc0090d150b3e0048a9c8593002454a40d78012035a163c0091521059600481648257002409542c580121e9215fc0090e450ab600487a284fb0024533427580122a1209fc009027d09c600486908053) (q (ReplayFast.packedGroup 6 0xcb431d843f0922135c0a2899089af19f415f832d087e18ec248814914ca0ee40a085970c2206c419a8fe72a9a0d7459587a3062912462cb8611036219f41e883d707a615b437a88f30fa6239c59585450a5510fe2cb85b30b462a8a196c5b31546165c15f85a3141e0afc378867d0b2e0f4c1ea962f2f8e03240a088f715cd0afe33e859707a20f5c3ea85f70c7212440d886110dba239419682bf0b461aec2ce852d0a5605043dd810d022e1e54be389e505d2278a15fc6390faa0afc479867d0b2e16cc4f597c702821aec34885a514ba54044bc432d8bee18e43ea8597092218440d882bf109a1b7441f867d0b660edcb09832d12f2224cb8f8a5d2a7e2922196c491076e17dc31c87d50b2e18440d882bf109a584c36e88e5118e0704378867d07a20f5c1e985a3087e1aec2ce852d00fa05040a487b5021a045c19681a506762952248c9cf0922186c26b85f70c721bc433e85970b660f441eb82f52632043429389eb0b461c74296896b10c623aa293c67d0922186c98c810d09ae17dc37885970b660f441eb81b30dba239429685a30b6d124626b85f70c721bc433e85970b66149c2bd8491152626cc2d1861f05ea1c744f8866b12f9124626b85f70c7219f42cb85b307a20f5c3cd81b30922233446888f111d2172430f82f5263227ac08685a30a59172633e85970b660f5c1e989ad132a168c36c97c689231bc433e83d107aa1244249870f0b911e6e26b85f70c721f54378867d07a20f5436e8831119a124424985c98e320294a6b89cb0546266a2bdc67d07a20f5456289d529ae0bd40528a09092606cc36e88cc8a4f17dc31c87d50de219f42cb851d0b660f441eb83d52a9e1c2cbb485270b462a4c78a94e48a4f19f435b87952a9e1c2c31c859707a20f5c1e983d50a56239447588f10dba234c2b681b309220504be389f089af17dc3cd85970c1e183431c867d07a60f54293875f0b921ec44d98ac505ea0a742bd89f1146a2394069874f11b2135a3d8c67d0b2e183430785270b92180c2fb86390de20f54bd584ff13aa5844944829d141228ac51f83b7019e1d3c12488808b932b84bd58aae8a4f2b742fb86390de219f41e983d50a4e239446c84cf099a03243a1962f0b922802293c5f70a4e1e6e2cb860f0c1a16cc2cf85a30cc22aa44d695551525149e2cb860f0c0619f41e88b1f0d6e1e54293810d2632273a2fbc7d50de219f42cb85d507a21e6c4e185f70c3e0bd498c89fd021a1ec4306860f15722c04aaa86b7159e19842e487950b3e236c47385268f63175433e82f513fa06cc37882bf11b61724567479b8faa1bc433e85970baa0f4c1ea81b10c221e6c15f88db159e13343a1874f15f20a7451c479b8baa1e6a378c5970de2183c2d987b11552139457047b18cfa0e5437885970c1a16cc56096af154613d458a46f18b662a8c59284d90de2197c322862d0cc2167c33e85970a3a17542d983d107ae0f543ea87690ba21c744e781b11202167437a88e90f6a1eec0a0852d14c2045c3d8471d8cfa165c1e883d707a64c641c9810d1fce14b447288f10dba15ac0d987bb13c91bc626c86610b3e1bc438e432d8cfa165c4b38975022e0cb44b8471d8c361c7426d8ac88f471f4c3da859c8e3b186c2768aae8de3187c30d86f10baa1c7431c879a8e3b1c740a089cf0b2e0f5c1e883d50faa2404474852d022e1da42ce87b50cfa165c28e85d50f461ec61968a548ed3175457e471d8baa1aec57e46f1836226cc26d88988dbb0f5c1ea87d50c72227a2cbc597164916761eb83d30f65165e2ea8afd0cfa1bc436e859d0bee2bc42d9962d15462054502859713111bc62ce89ce8dbb1674378867c8bef175431c864113860bd44fe459d8dba19f42ce87d50baa0f4c1ea8af115fa17dc2e3866109b22b7438e87430fea133458f88192a9a257c0a88a608e3b136458a84ff112e2b0236ec59d2c4a2bc22cec67d03621f542ea85b315462bf44c488210c72167450297c70de6050458f86170de91aee3ea86390de90f6e306849307b614b22eac6dd15821da438e867d0baa17042dc859f07a20f5435d89830f62232446787dd137e535c0528493092a184c385954f15e91f761e883d50156185424946bb8cfa17542e0859f07a20f5c30687dd11d614b408694e9139e1aec46147dd8ed21c7433e85d50b82167c1e883d51196234c3d88493014a02aca6b89668e3b16cc36e87dd0e3a2a4a3eec6dd09da139455746dd8baa16e457885d50b82167c45186dd114619f42ea85c10b3e16cc46188eb11de232c4248b1f13122a8cbd587b10e661f7445048c38c2219f42ea85c10b3e0f441eb852d0a56044c3ca86b7131d228e4e7861b0c86228c461867d0c364c6408685d50b3e0f4447085270f2a1adc58f48e191ca236433e82f50c36190c32f955515c228242e4c63f0b91230e33e861b2632043417a85d50b82167c1e883d70c1e14b447588cb118623843d8898891c3183c2d989eb036616de2db8a969187190c451c4d90cbd228651184f5142d199e24695ad0fcd16de1eb83d307aa199c067863f06a216da44bc6150d9520c61e883d707aa184c45045d58baa19f23b9c64316f51c762708a968bab190c5bd85431186190c2d983d107aa1754b17962901922044a7088970e3a02ac24988d71062212407896092dbe228c4c7471d87a2) (ReplayFast.packedGroup 6 0x264014807322f10ba631982e884cf049c24881cf164a08ac13395570236059c9708633081200a404c957705d328140d982e884572bd42d685a1131e2c0422283ab076e08aa222c7ff151258a4229432d89560cb2174d2e12a6e5954385962b0f2a0294aab810d07a20f5c1ea8f190c9a194444f93fb22f62394aaa8ab507a20f5c302853284cf54dc1e883d325c259548bc41d387420ba413381d30b1d02e605980b900510b1e35486a712c5073e2488b1f024e12440e78b252a6a26242d88aa307421f542cf83d107a6555c9708445014a281456e84d722f2102416380cf2105135e1eb855307da258c560870b0c0e13740e641cf963e2bf42d381ce893326242d68af089231fdc592444795fa1684578425989fa0962222c6470a22048c09883512b1a059401484090a690d4632385110c4a06e40f69295161205941b59446824f2c9421f87f7024e2bf4592843f139e0bcc58f8133140a0d44bd583db8ff62c521a8cac1036618ac31987d507a20f5c1ea8607113e2334a9b870b0d2e1262179cb25087e1ffc54142e9809a5024a92896284572824b148a8883a759544b141cfaa6a2622099c6471ce60ef49709557001207ba093c9cf087e04cc0e98127039e555c31783d107ae043409482f3156a14b44738911088e194a0e7c13303a6049c2789557021a04a497080a507b62bc2093c2e9088a10fc09397cb2c5a0ba426b87d3039e135c3e983510456111e2748aae845718bc1eb83d5045615144f8422ba63217941e983d504560ef494a8141019223dc55743518c5e5f2c05287d307a20f5c1e983d509e2124c46688d111e2227c4748941036614ac0a087950f3a08aca8889e2839f18bc05283d107ae0f4c1ea8ab509e2124c46688f1113e15b40d981410921049e174810d024a04a409384450a4e02940e7854f06a2153c31783c7088d153e15f8aeb157a0f6c2708ad4888b0afc2228a790ff22c42222c8050889149e17482bf0a4e2af43fb8ac88a4f049c094810d09ae0afc1e883d70a4e2bac527852d0f3a23a44aa82032a720a8c5104527a5ca179426b87d307ae0f5431784f10a4e28142a2c1b31d81149e1de81ef032e5e92174c2bf07a20f5c5628b0d09e218bc30382e9021a04a457a97b30a590ba615f8b0d0c0e18bc27883d107aa0ba43298911119e124c0568a2b073a0742174c2bf161a181c31784f107a20f5417444d7857e18243098abc85e70afc1798aeb0c1a2af2179c6050c0e2ad20e9c13305e6074a229cae109d221720e9c1d32c5a0afc28641d3887e0d4421f862f03a6114c3178629224a5bec40284478c120f441e984d7088e1e7478a8f251e3a3cd435a94ac89af0f441eb8a4726320434526852d09d25eca229ca0915ea135c2298a8889af5bec302862907a20f5c1e983d526324b9408680b315c214b416784e911ca230446c80c9099d074e21f8b1f036618bc31487d30c121bd40a491250fa6201426b83931fce4c6452f810d03a5135e53a8447148d12ce1e180d703d5111e3e983d107ae0f54307879d0add0bce09982bf1d62080c758862f05e62a0c4038b1485e754dc1e8962d2aae4b8408684b31e2a3c6457881d387a20f5c1ea86050f1104ce4c489cf0266051421f81d305e62a0c4028af1140a051c0a08b1f14c2521c1d09557058e01cc2234491845627ea179c141028a0bca223c3d107a6111a179c3d107a628141de81eb03de179498c938b06a20bcc0398447a2f2152c8c4435195ea1fdc57b4133887e18bc1eb83d30ada23ec41e8351139e04cc50297a5063a063c9569556831f2c943fb8b1e8267074c21f89cf07a2111caab81332c5629d4768855322f904ce1e983d70c5e15b447d883d2aae04340c781672a6e58ac1d083d1100e0c940998eb126e63c6478a86f50f02193c8bd4447888e114e4028b1e888f2a24222c7f7151d0d461e983d70c5e15b447d883d10aa06cc3b781e306a21bd430189cf03c60e8c0f080cf14e24c641c9810d2e96063a13ec27d28490c2e1c983bd0615074e0e9843e865b0e8431587ef0b1e013484a83ff0d62258a0e9cb2503a60cb430286390faa14742af867107a20f5c33686690cde0f4c36e859d0dea2394296852b022a05e43fb87fb0fe21e7c49d89391256248c38d84530922105437484d70886111c222901889af135c800845b2005135e22e845f2499124615f83d30b9a1244927900100865492248c491203a406c6f1800d2a491246036978d0b35114e15f83d107a6114c2e6923b244a3fdc0368de288a70f44336866907a610543748491244a3fdc229923889230afc2e7432d8a3a157c15f83d107a63c9478e84911e29074e59284f103a508ae1de822b2631074e302863907a20f540e982e9814a124c467946683a71ffc0e989a90c0a18e41e883d70ca62444473852d021a163c3fb87ff1511074e3028639065a194c302863907a20f5c1e9890f122223c447397550ada14b429587bb0282043408a879503a6269417489a2865b0cb44ca92e10fee2822248c4430b9910fe15f8b06865b0afc1eb83d5036618ec0a2854f11f6205c42a866503c60d44480860516210afe2ea82bf160610fc19682bf0de219f42cb85b307a60f5455589db0e1a0e4c57380cf29f623dc53281451fce26421edc3d107ae0f541ed443f857e165c2d987690b462aaa196c769057e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fd2463c8c7100e201473448c99192230a465c63113d9232640387ff1cd5231e6ea88011bb1230e6ed87fb1ba9226607090871186226462548c3819e034461548a38a22164c03b93d491431b542cc40c78192031a379c6f3190922660668cf490bb35a442e8e4e912f182c3038bf290c736bc0558bde90bb5c7c60d483d87060e0460e4837906e20f420d8ae8907b462c21a8fd4906f45e48bf84291fa5146601b8431156d06f60de851882cb010c02681a6816b059405a802890634224073904c8e4f1c9c410d48312c520560a18c628fdf1fbc10e8d728fdf08743f7480f9a26033c61c47ef96d60c9469947dd8646360a3d9cd3b1bb21e746e147b18bce474a0b2c1650051093e14b80e0816f02c405b4165849e511205bc0b702c91bc60b086f08f472e7c2d68e4e8f3705842ca806d034d1e2671285ad17151dbe30286071c051da603696a48e3b02548f4806703d91c6e27484f11b4d1c362e1969c8deb13a42788dfa8de731bc3ce8c3e8de3055c01446dd990e1fdc64240898b8600a4044955c8db353749ea46cb8af60a8c1794691870e5b02332c0e1210d11a62348531854a0bca234c1df05e611a429883951cbe0a646678663000e149c6398d1d0492591c41b8e2c8b631a1c33f87c48b470064006813a8af739543fd8e5a8a9f02b4a97453183be4e2c1794469aa1e077a179c1df0cca1a44179861d0e5a1f9cb57839b09fe198432f85f12d2e12d402485490d6a0ff4abe87af08b61a1c3c2829b0eb90bce29881df0cca1a44a8e84690b62153c17986f11c1254742d885a32d5a15ec41f45a3974e166c5fc454f9b5631343658db68a63199432281df0d22547423485b1018618742d185312a02197c331877d000e575c829453183be54742d8861d1c12153c38592ed073614c436c8e5b0756589c604454f98125ab430a884511a6153a36cccd117622d3c647866f875619ba2d1cdab19462f6c6db86d90c2a13842d1895a8db336ac6518bdb19f236dc30a8cee88d3077c33286912a3a11a436e82f30de231cc6678e2b0db23822378ce0b1c5a31d466880ad09c25b0a374c0cf1d8d1b76a8e8e7107a6555c244819928fd1b66056859a88d3077c33286912a3a36ac65180ad1b6e11a462686cb8b36372a35dd5550cc11a5e19281112d9d175605496c688d3372c23483c10ba91a4672a8dc90ffa396a298c531172519f6947837d064a5902338c3c308d119be30a868a8cdb033c31f891d0e865caa335d30f2e0d19963328e528cd35c54b5646659b921ffc72d42c390de0df41d38249058634822f1c0ad0e2609922cbc747272115be9cf90e289bf1d1c26f45279cae53e46c6449981c2424206bc3c3049a0e742e481fd0966035c16796dd252907f60a9811b03f9111e0558845105a51221edc38703910f5697496ac83bf396422383d503be0f6c22385970a4e0afc24c82a318e615bc4269669199d165e0ef84470a4e0a8c66785971c11077e22381df07ab0a7429341df87b6111c3328c0903be58b4aad83d50f5a178a332c2f51811193627f9696888f111c6e445f786b65a0a2f1c0e1093242422eacd6f0cc65dcc00345cd8dce172c28243d587aa35622e4c39d2e6d16de19f97a487ab1e74721400b80160f5224cc4991862034463045b381b24d6cabd43db87b6394a2d8c5b1015a02ac5d845b1996602a45f645a381923b6a2ced37f2c91166e27080cf0921077e0ef8e588a6702ac29941df888e077a2bdd28f18e60ea4639964f1c5514c61928d5888a71f6c99f44099b1e050c63942ff819e138417f42f3875231ca108c2f307f9049e093821087ab049c481400b824e002a0efcb9308a63724293829d03bd0aa6a39816c83bf14c42048527057e30241c681b10fa60a8c6398ccf1a3a58ec1d980cd049220fc44d928f05520f541dc833303bd15beae08d1f093638b2298c5270812302414e8e092db620fc94788d90a62165c2bd82a30add165eb6d884510e6151468e4531adb620fc46c80ab037619141de962f2f8e0a8c0618ea52cb2003c04f96530a624e7c81981111a96356c2be8ce487ab0f546c98d1f075e590a2bdcc3118ea15f4630456f99125974668454fac9238aa0f4c1e91d951516124867a8a6b044cbd74533a5025822229c40908a63724a6b80a50a4e0a740708533251231cc72d8d1d1c5608a4667453398e6126429995c110a2382468e8e2b103215f2299c4991a3e382c71683b30c2618fc27082ff210e14046f645279caa1fd472d44d788ae155224cc0cd019e342a248d2bd2b81114e20482f51b91111e3fc8e5a888b035cb81443f814a49f2204ce531cb20f6e3fb8e5a87af13c432943d5acba40e467643d38c8a20449cc89b481a718fc3a380d309364a6426f43d18c66137423b849b01a61d3ca8142f38022146a174c645077a0e54379897f10210afe30d84ff2c21099e1cf873307ee5da435a87e8831f1ad41fb4127824e10fc30583d507ae2c9431981b10faa227c472826710920bcc0c782bf2f562b041e89631144e39dc74b86230f2a2bc429586510d950afe59283db087d063e0c7843e84cf049c21f860b03620f5c1ea87d50c66178a093c2bf024e2c1a115c08d2c3a021c01441cf901e15d2093c9cf024e073c24c8127039e111c0938491039e2c94115826703a60f441e9955725c2059c08d82e92aee) (ReplayFast.packedGroup 6 0x1f1498c80072682225a4eec09709de04cc4f497970c0e11a427888c90ca6243c947899d2c260ecc14a844689df025c4ce8133012e27a44f38133134e13bc2bd8e6b0f9e21341db860718262774bd68e47122a358a4f4c5a70af5279ebcb857b133a181c0a28653157624441a183b7105e581460d49cb982e1fdc60a497d92fa2f5a4bdcd6d080635aa26ec7ef06824422241c1470f764ad21f3c8e90362120a04bc097026623bc26e83e7271625ec6ed498faa7634024bdc9c72ea654dc38586070c6613c405686531222233c4e543e789ba0f9c6ed813308d2169c3038c8709e216ac14e8d2c87cf04cc30382a512f65d4c6e48145076e0f9c55d44dd8266025c26e8e5b0c5e169c3038ce113ce306a26ec133012e23bc319898f0b4e0a9426e49e7ac6220bc48883d6931f0a946e448ef8c920a94286448598321fdc60d40978d96279c74a86231d2e1e5439795370546025c5f08dc702260f9c4c740978c5e181c3ea8bdf1b8606c40898407131e55bc242809711dd279e32482a30a1927961a1960493c709444d249e186a634824efc7b50ec12776473882f0b4e181c285811301ca5624243c4870a59276ebb98d7293b3059c9ba9556931326246d749d5939e38724e9d403196d273e3fd8e14939b544c71e49cbaa2636f24e4c29d16e527165a89631166526764ce8c8682672714464829b0265271e67087ff194d271614c8132936733843fd8cda934f269c4d949c399c21fdc66f49bf827240ca4d6cc250e3232024d4c221048926961df936292f7321c3ff8c5089bb181c4bd891509ba306c4d4963119565bc466644dd8ffe329c5ef8dbd09ba370a4bdc60712f6306c4d289a9905e24444a5865292f71ffc5ef8d3b135236f226ec4dd12f52696a7b9631192d26763fd8c7e93331fec609493d934e306a44bc7f1234904ce09989a5088f34a43fd8d2c826704cc303891f1972111c44b899d0c0e26b470e48cb8e2653ba099c93d1c3a111c49e89bf13321f944658133190d232e223893d137e306c4cc824904322634385954b0c462e3c27880ad0382232a4dfc93d134a26ca4dec7191cd926ee48f87e519c126e62778e6a900338644008e1e936f58c405782ae936b337c4008cda936739ac4008e6e93631374bdc49a989ba3ab24a5c4dd1c7924f64a5891f127a111c65c89a918ba04cc5f982191bf5211e0d88847280526b662e89a9845237ea4a5c94b127b111c4d2891f134e0e544d481330ff625ac2738cdb182624f412486232ace26324d4c9a5123e1fec66d87e518fd269e3fd87f71cd12696152844687a31f941e88cc29347113c5c549a1815a02ac5db499d8c8e26724cfc60b17e52676099830b1c09266e12493969333247c6704995815a2e8a4c9c70f0e2630a2481c9030b2516b65cd85ad1c9526465c78b6109362d1a470cc2f0e8630ea093c62f1321018603081268e97018c3a548c7870e238239fc55f0e7d202646388088d97247c3654761877e1d82181c699060526463028d1a824f1b34093474b8d9e1d2a4c7c5a72f6926361c48d2e9317182c3294989900e38524c2c3a707560ea461d4447930a111a4c3c0a30051111e6fd84e9088d2616278844692fb58c464f43e789ba36f21f2c32506fa0f22005c3e707ca002a4bdc60712f5111e472897d0ffe34b4011897d0ffe261422395370e1638f4670897f015a3ae441549858ffe261430383a7173e306c67080af0d16232c48a8d68930b201c3ff89850c6238f24c2c607173e306c7358e950c461e8c727865325d25bc24c1c91519d126062068ca692ff02b4b51497d804636f467e84471bb6113c653497b815e27b24bcc1131a6925de66e870f19c525d63a28dba92e7247c15349718daa164a4b7c3b91d510b1e16386fe92d72e7c3fd8b9692d32e743fb8b9e92cf38d4694874f1cd5259669687f71a55232e71e8c1b1196393a4b1c8eb1a22033c61b49559c3a252e3fb8e1a928f38f43fb8e3a92831e8c3fb8b9d0b5a393249ecbeb1cd63854609893d1c8d1fa697687e90c4655f249fc74316b524f63198eea9277144454c49398bca4f822cac5e70bca16520e2d35b038924ce33c92d0923f0a7c22349098a22244c48480949227010c0208556921301a4036950c9207089c2ca4901a602537418b48fb929e156227bc4e909ee38d2405c0cd1015148647d80cd0a4123ee63580d1187523de0d7909508dd23d63fb8e1691e74f5c2c9485d82fe3f0216dcb83077a191c0dd81ef05b602842bc418982e63f047e881891fb114a674191a70a5245f2405c0cf1a251c6e05f96b28d2303340688b3e8b5718d4425855a81b75ccc06d813a8a43033c68a44478c92111c399850c888f232422385ab11ca1cbc74a89152a6e180c011829709e22f7c6e18ddb19fa36f4319857d08ee236c40c9589105e244cb6f85210ca516ae46487ff0b561bd40118c1b1c7a5ab40558845105a512414b8d2c8b572cb4472444791920a5c22388e511921cbca9b871b004616ac69d8cfd17be376c6288dbd076a1a422d5c8c90e5e54dc74b8e950c46179cabf8795101634ec6b98bdf1b86376c15586331cce16ac3f78da50b864eb2223c8c9052e1bd43ff88c911ca3a54311872f2a6e008c71e8c1b10ba111c69648eb81a2033463348e58c9214322d5c60b0b563b12470c2ab0222334a468c43d0862)) (q (ReplayFast.packedGroup 6 0x13c43298911105e0a8c3a643d58dea33f21cbc60b0c0a2ef215dcce905762d7c22383970cf90aee15d852b029633f44028d2a8577192415388090e6618c44c48807012e2d72005c3d500160aec6748a4319f90aee15d800b088d1d365e0957b191918ce974957a8c632d5c04b8cf28577002c15d83970a5719f45af44798f7633c21cbd7ab12c90aee00583d519f9065e34082ba8017065c00583d508f60a8c69d43459ad21eec699419788f2002c0cb834507aa16dc69c87fb1a79065e005863108f2002c29583932f4a0e5cb5795570912065c46046319aa22f3410c8c948a57002c1ea8d3a88f3002c23c847b9ad21fec6b1447980160f541cb8b650cfa5eac69d43979ad21fdc6b34345868a1fec51043459a9e2f2c10c8c9282b72e0cbe241279986100c657410f849218c406884e92722220443f85d711da2872031c74f12e9002e4f383d51486230c6ed8a410c1606c432487d50c660ed4522891f072e1b2c0ad850d1d2e28a43d38a7f0f2a008c6e1968109e2142c4c58127121e2444087895911e2227c41788e70fe657b4baa847b08f25814295874d00c60d143eb800a82b71ed40ad89da948b29044e382191b7929065208a43877a5522520c6490a1a55645ef4a3f8afa2f5a51ec7bb17a5279e4f38a3494771cfc6cf4a3587aa23941cd8a3494731d1c6e04a35945219f45b94a3387361cccb5789b2946319f44b5498d8e162632517cd2d1a3a1cfc67848b7916e38f2515ce3f0e8e39b21eac3d50deb1ffc69643d587aa143e3ff8d6887ab143c1cd83c71456247c365862f0ffe28a448a8a2f2ab2306c01182b50dea0f544c54a2f8cfa2e7a515c50f078e28acaac87ff1c7a271c10c8c1a9457143c515867d145b1ffc5cf4a2b878e0e6c514d6af1191289e2788b86944b1ffc60d49b1936258c2511c2491319288664b8bcf0432354a50ec4e91da5209e3108826943716f4ae94a1982aa3662507c8d1141d285e1ae948e82170d740854a15802200340ba48d1942a23444f94a15885610dc21c8ff8942743ac86e81811f812846807976d084a3ffa507d7a12019283602683fa91f301dc0b64151890623e40a848dd801a04d2442c2ab11b90db61b3836d066e0c42241c6390905136e3a784da8f530d7477c411f856e047ca8b42d39cca198cb4a8006838f0e941bf83c9115206c408882ab038d0b0e2718ed484af20bcbce81c30bb20b0a0e3c885105e071c0e182d305aa176412e82570f512826aa0939091bb0c9495d83e4841b18fc10644db82a2237426d49b9aafa50c224dc9b909351ca639487ae940f5c4424d4a058c564aaca9a9537296e58aa501c5bd28d50b6eb1786430fb20a7430e82da94031784b7549fd8cbe16fc28246918d222d6c0678b3893f71eec5b5467b8c3a197a309c4770c261f4c38c80ad2c964fec46b835510ee19ea4fac6372ac5136e31b847709b63afa1e9d35b01b1034e1e982a501a50b6e16d881093cf0ef4aa245598c3215621e9cb73172a034c1e98b9f0ff254745ce43d381a60a6c1e949cf86be0944b3149a3ae6a5f124c8cb9f0ff22e72170c2ab05c119a616292ec87a72e540698b8716be0f4c5a48b77089e2db21e9c3d30cd21fe45aa46698ff210345c743d387a619a44d18b9e87a726445a986450c3e06e41248e71139e1f641e98e9925c2122404e857903d926464c88b55166e597442888190afa2d324c8c24913222d1cb488b3e932302b412489cf2a6e1c2cab6886d251e59744c849cf97425a445c6466993ce2d343348b2e89970e9c18f82ab0996225a0dbc31f055606da381c6150e2602bcb1894df1d0d034e5ca94b313ee2e5c38182950c3a1f6406989c58c8a58bc17482db0cb9034e0698b868e07553c38589cf170a2d445cd870316ba09244e28b33136f0e244db49c596ba2d4417a8b4304522e22381c9cf16a22e14aa786b70d5e1ce438387030e160e5430e80ad13f62ccc4e2861513e9273e5c382990c3a0e54aa786b70d5e1ce43818707139e0bd44fd80d316b22cf45bf96471695034e5a28b5f01a62e2a4fdc3bb079e5984aa849f793d62e5a4fac84511a659245c449f3a45e496c219900e93e32e7c5c9873f16d527bebbe89ff1dc127b65988b6f022e2d8a4f5cb730ffa2e7a4f3c0ad01562cba4e7cb5f16a61cac59a493f8e8a24fa40ac81516ee2e6c4018ba0902b20543fa87fd16e920565b887f917310b4635182d08cfb205433e8097139d27367018cb92c2e2fca4a5c09718b923d63fd88f4902b025c70e467d812e0a9401145a786462052277c3a90cfa5e4a04bc4ef13ce54dc38580970ffe04cc72d85a72e4e252c31787ff0c0e194c48888cf1399279e27780970ffe181c0998c1b1cb618bc2d3894b13cd27a63b58e4e93cf194c75689111ad220bc48a96f11c9d26e6948889786fe3a42277c50f012f13bc04b88c889df13bc0dd8097077a225c3ec839513725e94a8795372c56555c97081670d5e1b8439c81eb0e0e0de41828102937304cc04b89e9053e181c2bd89b3133218bc4dc43e7907e0f9c42149dd922a391a4ccc999183526e6b18882f1222139c3294897812e269a343c915199113be04b84ef119226e4099857b13d25e5c3038653121e4a3c4ce961307660a6422344ef812e13bc4ee88c90266269ca9b962b0d5e1ce438186870f4218ac4f481330c92) (q (ReplayFast.packedGroup 6 0xf54b4f87f687ab08643f28397097e052c01180ad04aa030c751891507a912fe10c821508f7143c69d439791ca08661cb8219071e0a944ce8edf012d0e5e31a821908f624541528215012e55644cc8397136628cc14a86cb09ce275415d84bf0a3d0e5e15284f7054a086423d80972ab2266475980cf054a0e5c71e451f8c6218142d5447b854a269a10cc2a508f608563248219042a0a121a6c325115e20741a683e4888f1b5c18b4215853208644d3851f14620e5422385a1133208549c5899c842b08644d3851f14621ccc4d987a7042a086445b451f8a3e18bc10c855b2a1e26ca2adc299070a147c31792e1014a54dc38583950432111422383bd0492267413288950ab518be14c82191332147c1ca8219088e16844ea8025107e4a3c2ad899d067e5b922d0c2190fda1ccc3858a231365147e10c89a687af4b54a7542b5ad021ffc15a43d58c0e0f543258dc30a3e1fda1ead57b105e244450e87f684330a6c15283d504321b2c48f82a507ae1ffc4778e970e5e3a543ca95370c460ad44f487e487af0864365862f054a23bc74b872f1d2a1ccc3ca95370c06188c3fd88010b421c1c5ea83d7121e236451f480197b236a4012883f11b215f46da47fb97c21c1c6e342dd8c5e0b7210cc2a507aa0a944e383850c92143412482191d6254dc011870b0c0e02b41328875114a59243fb4219854a271c3f282190fef38f43ff8dbc8fcb28945ef457b8af63022312c6252e8d0b762d082dc8fb7432483a856921751e9e2ad80cd076628223d1c0cf03c303d47e481e087b74a041ed478f8492211a3c4c06902d91dbe4498d828ed7539c453451f8712181c05781c9108a234c42481b10a3d182e9df87e68a3f182c28f960c83bb0e343e981450362142c08996ef2f5e20fc94788f113ea077417e460b8c1626c2392cc132c8e2eda383c5a10ed51bde1ae979a8deb28b45b946dd93da19f44bc46538ca6376a0f5d317225201cc0f542cf859e07b233ec111022a2f62266c5e10999199e38388208c131e9c3048c3480c7018c51c451f8a3e243223ec47d104d0b0e31b82c28ca7157c4ed44bf89e612fa328c6112dd1193e2cf88d0850b2324142415587520552319c1770cf900ce20e80328c4f115433342698fb609a2310c45512a50b4601c82d08c131e9c47046058b42391a2d9c7111c3d16b619b89a882ab0edc1d98d00823f055408f447d837e11f2259c97d1b4d11f6310860108fa209a222c33f079d0b2623b895683fb042c1e181bb0fb2555c31582c90742046cb31825106f21e3cb15410badf6042c0a98445059d042e1e184b303de046c0fe85ef021515ee51e8c1a8a5725dc65e44c9aab2025a0eec1dd099215b2274c995174a308221fc1bf13c50f46003910f0ad2461a04bc43f07a219f415e8097145a27221e8c43f029619241e8850c890b2cec5a187fd168d10fe46483d1857a0a6404b43978ff638d2157c389055e5e7207fd2c501fd0b8e9aa973c85bb18cc4c542adaefa27bc4ff88ab14e50a06211924c83b305ec42e413393f62e7a06cc2512889025e04b82bb001628d406c8b4512d625a448a97ab144e157c5c8862f0ab61dbc42540d9946a0e3c4b780d8821f0e3c4b740d9812e0aec0058a3501b2157c0b7814501c2033483640d992961b74bd5899c812f04cc1cb82a30266043c1cb82bb0016025c0ef95592f565e5c63980d9109a20bc0ec957b199d07665d887e517d9025e15d800b072e043c09981df2f561bd433e80970fca2d3a099c57b021f043c15d800b123e04cc1e889ba82671b742408133123e5564402410f821e1fdc1cb82bb03b20a044aa891f0c6a556448a83d313990a0648f91252f5618d424285b3138508563fd82291c69076648f81d9055a267c1408214855b556447a8800850318d406c884d105e55ec4e987fb197908565f887fb17ed076648f8635224a076406c89b5109a20bcabd893c83b30e3c51987ed049226344cc410f8fee0e5c15d81d90576043c09997ab055a0854305864f05010ab609997ab123e19444e1894704320a0641a843f0909043e48f81332f560a0410a86090c0a14ac665810f1ca10a0609997ab1281085631a80d9251e243cbd58a1d128d076648f81d9136a251c31a80d9109a20bcabd9647042a53c44e541d982660e3c3138a332a961fac48a870b0e4a0ab451181d913310856b23822909d2194c2d685aa83b3092406683b30c6a0364428887d050208549c8896b071e1e24403864f106a5854052807d01060ce40ec82dd05c61bdc12247898f1208a43d148078c6a0364947890f0b562874aea47f78576002c40387f68f4f1e9c3a7874719051e9e3d38c6a900f317448f9125100b309c5d6821918cd043e1da874f021d1fde1cb800b133a002c09997ab0db91e9e3a28c64812f025c5a04397872e0bca37ac67d17010e5e1cb82bb0dea1e9c01187f70ffe306c36587ff138e281c71e47f78046201409986cb2ab21f9466f47d7a5ea240a3d3c6f5072e0aec011891f0fca329a37ac00b0dea1d363ff8c868deb002c6284397872e052c47246538c12181472446318c161814601452b8c121814713439792e60bca15dcce905761f7c4b242bb8576002c1ea8c371a5655641cb8447122a5eac5e08d191a0a16843658c8d1a5a0e241db96c11a210e5eaac8635088e2454bd583971a0a) (ReplayFast.packedGroup 6 0x86011815f004201cc03840f3a8fe07bc1ad966080e7187c17a8645054e39c40cc947f03de0d6c37384ff2cc101c630f864527ce17dc93d4021804600840af861f05ea540432287df057a05dc1ce928904ea4c0c2e4927b002e056416780c900e201cc0d080f304db1fe472740f38c1e1e7430f87f90dce38f46d08e1d09b211dc07941a18abe198c3d687b30ca6480489d92590ac649c42e581a112f60bdc91040f38a1618dc1ce927b01e604340ff88831116236444788df099e22c42b1852e81e7002c1ce83dd24f6029408681ff1106222444588d9105a237c26780f30b6a14ba0e6c7df0a19057e01087df004616dc2864021804234ac011815f05ea008415e81d519fa34b43fe8d288043008c0af826d004213fc373402182be00840e6849919be386c2278e3a8933057c0108e6e839b4a249818e6f0faa18e470d8e4d039a38ea136c15f00460bd473886e70b960a9c94485048043008c17a82bd0042075630f8645037254d497081672a3a1b9cb1594fd2a6d02c698782c48043008401182f5054e555c08d92e12a6a187c3ec855f0c8a0af40dc8727016211fc300851b0f1a5bd20e6c50b0c1a15f4b48847711b60d5444e415f8016398c01184c9057a157c31583a12a6a3ac474a962b2cc2520cabe9579027e09b4003411f882a0212035c5cd1ce1008e0358023023e04a63fc8c86823f04a40358985004618ec08f85c72ad202940af80cd0a863b1a08fc11f02bf1fe4696411f857a1f7c3d680cd0ff2047c727412980461f7c03583c70a19047e3ce849880d701ac15281cc80d7314425f81cd00461f7c15e84e709ee01ac2788cfc80d7171c30f81292c3617bc9d5894f00d6194c003406baad20754094811f0172057c0d3806b142d13de67e80230fbe0af43d987ad019a1262278cdaf130236f2273d3031b86008c67e860f2512376c28f8dae897f0734152850e88f3002c06780cd1a190b0e0058d2284db002cb8b41cd839a008c69481f98fea34b20e6c1cd18fe008c3fa8c86839b13240fc81cd072639ac7f38d9b0b1238d20e6c023039a535c052962d04da1fd4727426d8f3a183c4cd87f519c10736b169289039a391c3078e151cd6159c71a41cda9ae4a2405281cd0fea58b472741cd8fea183c28587d31c3a13cc38781cd1c7907e627b84c900460a9c6e18dd50c1e142c94380a525121f4c6d784f30e1e12fa0a6c2491289008e0118d2b0046053475892e1014a30dc6968d110b363412011c023190a05340118e3b1cde0a841148cde804707e430f814d00460f1c15e81b907423ac4a8e953525c20384b159537014a09b435787212afa1ebc3ae813f04d20f144b182c3190e319c613844f18b90b0e1d381b32d1a423c0038ebd058621343f884f119c10b0e19b908083f3002c731814d0046002c63c83a10c565a3442696af2a6e3a54437870b0016383c3758cd4829b008c0a681f90ffa39a20fcce6f029b008c26483a129aa0f1cb3a95368047139c152802280c705243dd907a8047139c03182bd029a13240fc8d2b057a018c273814d099207e494483931fce03843ac85ab058632046148023188e3b243aa42c38b561d641da880b251a361464e8d9d26fa165c27d887f1af2235416141f98c524c64b16855f0d6e5534aaa86bb01c2172c0cc957d0cc6102c10a81f908f2001a0fcc55f0cc603343ed80070f76360c2758d9a829b168469585a1190a018c27385a12c5a0e4c0668fe7029a16ac9468d7f03f236122d5c7450e9e38da0a6ce49029a362a2d0d50f1409156e0058e4489cf139c0108eb11bb113c643789e089cf018c273855b18a633fc6d884f1260632a42278dbe8ab754d497080a50a1e5474a9b855b189230ac60f844f1895156e38587d50ab633cc67b8cf50a16183427081cc8ab736bc2ad8ca1089e36d22adc60d0a3f159c6de450f8016373a273c06309ce314c67f84f109ef4c0c15344f19b62371430685671b7d139e628953525c20294a9b870b1baa1f546d78dc309e6142c30684bf839a36f2031c063097e39bc9738629263258b415e855f2f560e5c35b954d2aaa1aec8de80e10a42172c331957d08161f6c27384eb09ca37ca273ce3909ea37a225fcdd90016018c1d08dd329aa4a240598e99054d018e7378063054a12fa26fce1d0a1613843068ebd039912fea9b962b2c5a0af425f4411801638ca031cdd92a6e1c2c03184111b8254d497080a51b8e36cc65584e108ee18341c284972c6a263a031cdc12a6a018a264c00b040512fea8794b688f7002c6e9406381c218dc62a8d011b8e36cc6eb85210eb206cc031850b0c1a11dc26f8ecd29891046005951d1ba50f560058e62872f002c73242dd8ca61e6215dc0ab1c390ad62e790ea850b304c3a18bfc84331ff46b142158e7e3112011c0231871031e1af9444812f203c011c0d1019a31a2005c64904320a1425f82bb056a025c3ff83970016085414b83c3122a08640118e4f0fca271c27882dd0822031c17942bb872e12fc0a586330432556437a42b580160a5c10c83d5138d085615a874d0575002e15a821500161d3410a800b05770ad410c8c50856b08643248285056a13c4011c219042a1924286847b0296008a15ac397097e052c48a8219042a008c30384c9138e247c15a85ab052e0aea264c39709ce132425f44e784321f94abd883f251e)))) (q (q (ReplayFast.packedGroup 6 0x2fba24cc00b1791114e0058e3087bb002c5fd43d7801638821e1c00b1b010e760058bbe865b002c67d431f8016397217fc00b1a990b760058e2e859f002c63e42c98016384a163c00b1a4d0a3e0058cd884eb002c656425b871216ea111cc1904371fe460d42198c3e4aac05c42018c6e1fcc4ae895f102e2064266856a83eb16fc32185fe802b19149f7958d002907561fc94a500863eca0e9c38128aa5bc2042c59d0af901660058c0c80673f4489f9153048a00cc8b38059010a074c8404085a27e3f440ea808522d5075600580c900623c44787842326d24f246f088bd117e03b41d6932511c641140248099120e45c434f934704120954124825b05561b84a6484810eca13e202ccfd1227e454c122803322ce074c8408059010a0a3c8b584c122e5074e07580e722d6505c82240858f06115c99681d280b33f445c18059208a03b48b5878308ae569c0e94059a82e45ac260877b22e500ce3678059006210740ea908100664f0c45988b90eb64d24412821b27ea4d9c042827905e2157c0bb874b2d7a510c884403383aa4204019875b26924fd4178841d26ce157c3679581090213848b587830a0a11848b6940d0f3100ce20e86a500b200c440f885711660214af1820907d602b412a8115208a00cc87141d5883a1a9402c803103ea0fac9a5848103aa207c42b808501ce578c1048177208a095408a978921c6011487d41d58d9e01640ea41f58d9e016445981d58eb64d2410d80d12b0100ce022841d1e223c3c3708009090244249e180330e9622ca0e9d13f22e21a7c0fa9417208a5dac103885703a645d435586ff0ef21b4c8b980070e021e1c51b41d3a82e4114103885b12561a7c7e881d3084e45b4ad692a10a921204368975b22e61f7c38f41d3a8123f4402c86cf040e215c3ad821b04f24d2434f894305e2563c9b380e702ee0624062855f21024faca2f413f8c3e58ca00ec525003a001a092ce151be2366c69484db1c69046e396820f12722244b4b40b9803611a40ea80898a1a0224a9a80b92c5655f410082c68173555c08d95350112049497083a10c56006c234962b2a6e55f4a41813f0e1a02e4ae840c78c5202e401480c703ad06860058ca51ba236b4b358cfa8113143404495352aae006c234962b2a6e1abc0d0819f032a088a0d0c1252c5654d4abe808903a64b842648eb12e124c3441b81ea81134b840529557023654d409283a10c56006c23485c32c5654dcabe94830d5e04fc3d7870d0a2e02e49d68089063a0682044c01b08d2024c97081672aae046c044809d0b8654d431587d9037206b48e48471065a11ba0d0c00b034207fcba683c9114e4a3c10c8c7884b312aca52424d941e193c12689f3085e48e2126c43b2f01088eabe87af0f16103c2cc41ff80165ac20fed5bb112d07ae0058dee824b006c234812503ab17043b94125824a073e15184c88343002c6d68c4f1b72166c6e94125824a052630f801b2a1611a2092c50d0c56042e00581d480d7002c6cb401b80360086aad8002803700840d0806b024a0a7400d80d79ace35a43fa8d628163172c053406b803601acacd80210342006c2af822304e901ae00d8d3a808f0654188401b80420a640d080210abe0b3c331806b068a02c400d80d70c8a042c1e181ef2c4a39c4373804703d6066426c93e7014a05240e787f91b3e38ec6fa831f0f76100c90841cf9cde38f46708e1d1c9e18dc2858612829337646de8ca71b5e1ecc164401b8292006c3fc8c8503fa367a0a4cd730ca631446ed8dbd1b4a052431d80cf08061394a7d87050bc2073a058c1a1059e01ac1a280210abe19c4a9a955725c20964b1595371d623a64a8e810d0236029405883a30f2a1c2cb8480990c5a05d416e824d05fe31146378c6718ae0f5c0ff42ff83fa360c6c48d7d1aee183417f424d990e38f41268e4e85bb157c3318d7318a2376c6de80cf00c501ae010806b05ba006c3fe8d9b03fa31fa00dcc870036368216ec55f05b90d162e58928859f00840d0822304d30a6c128c25104d2200c3fc8e6a84d337543fa8dda84a339a473787fd1bb1093606784de84470efc30f81b9074254d4aab81672c5654dc08d86af0f5e0ae4229824d04a2273c01486bb27d2088a092d4e9023604941dd962d053a553c35b953d052a52dc49a86ba84b3187c0dc83a12a6a547475889cf04d258ac394953680d7042c03541a18342008414e84c884335a7c71741a1839a0682101c00b19a907f618f82e083ab3a5410141a1801600840d080d703fa398a0d0c39707aa002c1d086390faa143cba6820318f2068431280a51c5e033c2cd8ec71c1e139412c8dee8343002c0d98e450a1638bcb4f88552c1a3ac470740b18c5606e4b1595372afa1294058415f801631e20acc86f0bc5008601081592ab633a40ac955b0042057c17a8393187e35a46a88fe70b1234ca0afc1592ab600840d0959902bd06860ac81a10042556c0af8d691ace075410c42758cc60d1400341a182b2556c01082752b32068213ac1592ab600840d082751ace4b84a9b80a50e1630fcb46884d10de55b464a427582b2556c0108c3f02b24a1c052930325120e741d3955b004218ec0668ec709b2198407085cb0eea543c8418d491aae0f8c6a141a1aab634ea0afc1592ab6008469d4159804201ce01180038016000a011c00b1abd) (ReplayFast.packedGroup 6 0x1bf411c823122de44fc8a9869b0d861bb4344892322e64bac3be95f92ece459c1f680c286a3149424c85430c66074a0b3d62b0f2a0e2c064800302ee0b4c0b3864706a227640f6438b89f2165c2ce862906fe555c001810d110a1662190c9a1100213c20e1c1c307a90b560d880a90492174a0e1c003063e0a8c03581c306420b542ce81d10b9d0c8627c81d1176d0b5603581c307160c7cbd5832105a90e2e2cc81d109310c8640080ad03a2168216ac1c3063e01acbd5838b03a2030c16a824906150b560e8838506420aac0bb83dd0e165edcaa587950c4604e40058e9b05aa3a741e1888287bb0e141ee953b06150f76bd581d1097e0e14155886d10ea22941ee96490bb2176c1e1c89b0762136a1c5c31f2f560a741c541c3863e5eac0e185c90b9a145c0128845105a0f0c4bf830a8387070418f97ab0386159c278802513421854422884311a6221c46387952f6e1c2cb2484f68387008c1c4831f2f56070440080c3072a05dc15583210222070c421888705aa1e543f58623137d0e2e27c85b70b3216742d08607049202b41c295372c56555c15583210e161e54086887080d70c7c152806b0a1a050c0ed831f000602240bb84dd06824eec011838b00b23a64aab8017260d0e2e0bb81c1022215ba130c95110de0e2c3f187c904c11d96050853a84af06c41be80a904ad124e23b84e1092504ceafa813285031d943b982810eea400240dce6b29f2366a407c7f71929202e64388098fea3212403d39d1831201633c97d8900302b405484be8b6709542d947ff84aa26840548be28ff71f6412847f38fe6216236ec6c928a519f636e867d178d1fde088811518091fce1a3804d25251c1e6b181110e0d1fb63b6876720511f9619c82e48fb737d43fc8df680031b340004033806645a23dfc6570af10ed645d865c874f0b1c19683b508f50b1e1d583a7058d1ebeaac80b88f4f5c7c2ad47319082156a253c731094d1dee19789248ef339649d88e4c8eeb1dcc21090188ee71d941408437083e400a140c43b08720a023b2ca112eda10f421392428eab1ff460d46bb8d7637c23a6c45128b51d2e8d28fdf0302445a0c1d117234a060c8b947478bce473a397c73304a105e688a8fdd02f243ba351c6a3229e1a848a046a38d4a1a8c8c14729831644420beca1302fa05e40c3911082fb3f640be8fc48e4f34443a18d2c84231a04108472198fe200c642471f8c520cb41d985968e2317a4a46470d825a286a377c6450cf61bbc282469787021a5a383cd63022a300a382d5550a091bd632185c110211bae30e8cea84031eec10046e18e8a22da367c7450e8e361a365c9db0ca6372a35dc7fd1bed09ce2d28325022a09ca34fccdb068733843fa8cde83970e240e5826483f303e493f81c282b313ccb9740f58616056414c80f50d9630da0acc29903f234aa07ac1f9053234ac14c869f0d9e1aec15280f503b603843ac8a8b1a2103d60ed85211a2a342427580ad01ea5b1c415834f0686056235dc29903b6038415287592a9e0e54367869f0d761b84a6b84ad1cbe19ec3218a2e8dc32eec5458bc48d77553c385838901521aec68a96c705d70bac1a7881a8d7702a41db86ba8d9f0a7c14c8c8c8d9718743ec89c48d775b1c68841f98d3e0a640fc46af9fba4144073908c8d3f0a641528d288ce703147e2818521b9193e63f8c850e1e31722d9cbb901522fda295c52b0c9e1c4c2d9464f937a386231acbaf0e222fd2318c99318421c4462f4589935a316a283cbb511962fc20a3c145028e310a203c0a909210bd61b8800505c907460e882f5061506ce31a873b0a0e06cc8cc430b89920a7416141d184f2101c73983bd0c8e07bc1859629072606e45c196592d06027c0e881d726ea17aca0e83ce880f101c293c3931cbd117e8b88fdd030a43ba203c2f505a506ce9bd8672811302240018630811306cc28f850f00060e5c0448059070206c42648023080e080c054829b0586092412b887b1cc20b72203c40705260b0a203c381080e057cb2e850d109a1ccc41796050bed101e49685e5021614320d9c50f064a01ca0a8c45f00860ff2000c2f90f0e023c3df8001129221ac9b6412587361fac3ca864f1baa0e6c174815101a60cecaa685cb1d9e0f3cbbc83bb024a31b47118e410b12392a092c1250eb2381c2938deb08ca0f8c91f4125824a39aa0a8ce471c6a0ba40a881b10c22044c0d98e6b022618441db89f91ca906ce6388c5b190618dc23b87d5080d054617481b318e22eac641971907760ee43048151188506ce735863f03661f5434f8e151826183423b94e9021a101a34fc469180d162668b85891b35193e32189fc8a6b18ec0a285348017002c60040d38016034a169c00b05a5101600584048b6b002c2da464b80165d32324c00b2e6118d60058cd68c67002c673463180163512317c00b2cf918a600596648c4b002cb2f46138016322a303c00b186518160058e108bff002c6fc45f78016383a2e7c00b17a117360058d308b93002c6bd45c3801635d22ddc00b1ae116de0058ba88b43002c62c459d801631022ccc00b1879165e0058c4e8ad7002c6d14567801632422a1c00b1aa914960058d368a3f002c5ca45178016326227cc00b184513de0058cbe89e3002c65a44e78016329226fc00b17b9136e0058c10899b002c5f244bf8016)) (q (ReplayFast.packedGroup 6 0x20ac947882f09bf2794b2744dd8aca40ea26dc04307f2135630c871685ab17a416a4415882a1bb21f5c41507d510ce20a934a82e310cc0b84435886a05c2218c43102e113462768170899b13940b844cb89c605c2261c4f502e110be2178170885b10b40b84439887205c225fc5a902e110a62148170884f109c0b84425884a05c2211c42302e110862108170883f107c0b8441d883a05c220dc41b02e1106620c8170882f105c0b8443d887a05c221dc43b02e110de21b8170869b18fc3d142a386fa0d32098c5b9054500560988014865b0cb44f644b98b5628aa028c45b00a1126e1c787e480bb017436e42f586c60bd20a8c6ab02a11266375800287cf18341f344939c3a1fe470d43e388560f8c241cd2d0ff234aa215ce3d0ff238ea1f1c3e30ff21d3c6428e8919bd0f8e670849b190d0ebea2d97a904990e1600c88dc870710ac0b842f789aa177c26842e1a7aa144447941c385c2070c83d82f72159070e17c81c285c341bc853420d8b5e05c20a1cdd5028639a41c18323075e083471a41439baa0b847359039109e205c48a8e470906050c72a42e19cd6358c6ea832305c20e1472a4143863e190c191839b0c3a050c2498e472a62197437592ed2b5e167c2df817116d2304c960955522ce0f8c70a4493a9c20c7a1c2c14305e205dc0ed831f057a0e141a084dd277653840bb89d91e461c1c87144879fb6465c075908a83f74bb40fd87e688f70bccaa581de803b0074740405181a6171c028447988f211ec3b197392042039c831447ba0464354073906488f31fb43b3876d21ae039c833447388de0a0427d9094876b190c1da4083810605c2238c0d308e213fc5cb94d701a611c4256954f296111c630f953108e20bc44f844718726397c5b544659db205c2227c73b09d2414421fc6310b1110364d0840c80f31b8c03c864325f110362d98cbc880b01a4b1c93f102d90b6e0d7818901a5069e0d382da880755f498643dd8226370a1edc9670dc21c9a1e1c609028a1192126c24d08e605c21d6cc510ffa321a1cece470226304a1c5cd63070b0c946ea437782aa5d221a9cd630222304a14ed53705390d4635893508697100c0b8432d82ee19f20e6c75f039a002a140c471050205c2065c07701950ab6156817085a70f8c0b842bf8ae617742b842a38c8614449d8935d12750a7697781388507130c8c741eb81560a0a0e4c43f18ed05c66fb81c902e236920e4cdf705a637c40e48be703a20a7462b8de71a0630b44b1891d0e9e214443e8819272215f465792891bbd07261698df103920a8c65741c9865a37d41c6861703d60b4c6f880a91bce072415f8ddf081a0a7468141c99bee315c0e4935b12390cb60f5861d05a637c473b8caf2f56377c6fb829d06590b4e6fb81eb05a637d413d8c570696377c3368de6869737dc0f582d31bea09ec62b83b70e6632bc6f396c7014a02a4a6b8be685a71fd46fb417183d61aec3ed951d195e05c45f38eb11bbe0b4c196cd03089e379a169c7db0d7605c45f38eb103d619c41698c5682e31aec0b8829b1a0505c60b88c5703d61aec3ed951d195e08a46f34171838207ac35d87db2a3a32bc1bf861d07561f540b88ddf0ffe5814b138615108a21cc1968d030f1e07cc1a9870b25de3502196c29b0d7505c60f586bb0fb6191430e817085d3102c340867f262e005c00c86c685b705f406941d9818a076433942d58be21972169cdf71bbe07ac1e386bb06ee547465780ad0b36379a167c56323210aaea36979e84f719140dd861d0fb25f1c17488692a9e0b6c32f87bf093e1bba12ed4df0925087e1fd97cf07f1081e103825d10b624ac10f41ff8c2a239c41796ef02261694285834b090e2272033c61f27ce49ecb59806703e10796061903281af566c3d982a501ad071e6b18e690f3a391a035c5c1034d002e005806b0a3d06de0db8525070212620dbc37d070e137a035c3d5063e01ac0db96af06b655d416941b7863e0a6c18f82a1063e0f5403597ab000602e4324831f07aa5eac07081ff00160224840823f046e08f4117908b20fa3eec83f86c300ae071c21d9087063e0f54bd5872d09b25abc1bd808901c21c7c001827b036e1d4c23c8ec703ca4a3c11b88a709720f2427341b78b3a13e416785970b3206dc303427b8112038484081ff88f2057a035c3d5063e07fc18f829b000601ac01142758542030a0ffc2a50f5d071e01893c70e91070e180907080e7030c0394167a08a45bc8b6917322e214648b3407386424112035c5f705ba138402c82c30156185406883da80170f540e1800b00d618ac085850f00e60c940018177063e0d047588489210101ae0e1831f00060a84011831f00d6059c2e78517015218cc34b416780b20c7c0358325038e080a035c0030b76139c26f852505560e14088829b065a0eb416a87d508f5002e18f82a107aa070c0358177063e059c001862f068207fc1c5813921c6002c1a841ff82ee18bc00183411e1e3c4413a80831fa20a6c1189153073a139c2b385170c2618940ff83c904f61daa1cec1770c5e000c1a08f11073a16ec26f8525065a0eb4155838902220b521cec1770c5e000c1a08f0f1e22008c312839d0b9e02a434b439d8996071c1ce4275899a15ac20285c3038e09d21c5c31f07163f4407380eb208a45ac27e80c287170c7c20a851d0192) (q (ReplayFast.packedGroup 6 0x54dc3ca870b0546235c14783ab0792080c2fb854f11510a3e14782c90c1a02b4b248410836f143c00180b9036e0f5c0118089074e1cc402c43d7872e143c00180b9036e01641d58089079222a441782970f4e150cb0b856685ff000c25c81b700b20224287864b0792229c454928f105e1504b4f82ff2e3e0f5a2a0cc6f2e3e166225cc50d01721286aab8c771d31070e2a0948a823f19cc34840f38c3e1914079403b8076248c49392eb264a208c1f58209022a047a0b6c0bf2b8e05b2047c61b28c9019601e86fe80c3130c2688e1480bb03340e1403d846600f202bc68922f500f6356867d0972451411f86ab0d4e1aa437c86fb0cea015c90b923124d247d401e936110ae1d6c030840f05de4314966805c80c319f425c86a700ae1aac37d82410d21015e37c92cd0d5a19f425c9145047e1aac35486fb0cea1a4c02b840f05de5ea49eb85df0abe0184032808f00ba42a48638c7b20e9023e8f691f91fd247dc895817123e64ea48fd86c505f6023a02ec05d20264864a02817124d64ea492f4065a3de48cc02e90b080c3219499282090bb22194992820900ca486c8f68fef243242a489681710e0209fc030921327524872032c2cb2339015e356867d047e1aac35486fb00ae219499282410b2d015e11f867d0d561bec120806500ae15aa032c6bb1fd1015e35e80651ffe491c02b94050d92513c25091d905e21b7489940658d7a019448b93f526da0bc425087cb0b063f2c20e91308dbb160c3e545d9af8248122cbd1450bbe165c9b0856ba40a482c20e8fee897b17640b8842722f112e637c86fb0a12141430d86ab0d4e12e42b584bd0532037a25ec0a1013212f22b5c6fb0df2142435386a90ea2094225cc6fb0df24d0c28486a70d521d4433e86ab0482094414f80f505321424b1787510d3e09244b184b90ad622dc3a289668ad7435c3f090d8897339bc25c8e3b1f7e42e420e856a8d8f066c01391e88abb1b343c3855c8d7b1af49168ff5084e488a35ec6bd02e2107492046bd9ffe106480646918d2248c235dd1ef083a47c2358c7510a111a562c294fe8d23491420e90108d133f5c20e91868cfb1be433e86fb099a38d2343cfd3084645e233ec6fb098519ce339841708463fea339d229085e4012260c4c5098242122a8ca0d0aa2166e33a859b002e4c32324cfd3085a3f6a323d0e921da10ec7e04635885e45fa319c08125ee0c4a318c9151c9d18be3438c948c531dbc7154617a9fe51e489492c88ba73c9c78b81710a49165e2e99249202a107491a43198632165a263c4c70c2d18967ee9181083a4632263c4c71c75185e70a8e370e32330216dc2db0f720932302c74d064117fe34086750f4207ea2efd1452f4600f47fa45d38ba648ac2118ffc8ba710bc2e945cd88523f5a2cdc67707e611fa283c507176e1c4c31a45938b9a3f5a2a2cfd9084a3f52292cfdb0bbe3f62280c4931b5d0f761ee8bde89fb086c5ef44e7800617040b1833109ce06b2229c5e50bce114a190c32109fa45fc20b918a89fb10b42109178899745a48b3841b22dd114e9b8859283bb185c0ee42bf869612fc15f40af8c2a58c4a6f80ae87a731dcb314321a30e45ec20d9196858f0a945c584c90642034c5cb8453058e11c45cf84eb07a5114e264861b0c8a1492203c61b0d390c8619084c908e22e5c26582c7173e0f4e5a28b3516a6033c203432189922e5c13d94b0858f034c39982c7052a181a163c0e10d221d645cf908f127e259a12bc257115107f61e99402834323148c54073a1aa1dc4863400b8a0213f43af86fd05420a940fe80c3064206843ef800b01120bc416380d3209e01cc3be8781047a08bc82990511f5a410c35e869500fe166ca2742c78a021d7c27e82a1054a07f40d087df0016022419b807283430a94150850109fa022414d82c7034107f615282a10a0213f4044850f03fa0a6c163c2030586225c45488ad10de20b416385450bed0b1e302897f08a507f628780892a6e1c2c14d82c70586080cb0c88a7049207f443c80ad0bfe398416446138c7a033ca81891c8c0f26445b945e98bd2181c2b285692179181e83b90728bd3430c868856320f5177e2188fd28bbb36f40678c508bb7176c85990bd0836432a2edc5db215e10c485f45db8832109485a45d99faa10647e9401b803611a2250d2372496107480b409d813a12822e6d197086a45ea2d5c5ab0b99174e80484172029173e8428429211517367e98fdb08363f522e4c4cd0696461a2e1c7930f8916ee99b85968b6f0b4c82345b39faa15847ec45af947639ba2d5c5ab22fe10748c545ab885210d48bc45a9a09210a482744a1894211fa2d0c6432669167633a840e8b371d6c490841481bf038406f806f2f8d165e9ca83168abb09bc180855c8b1300341fe4573a2e63f7c0bf91168ae34094931842324a906067e8916d03024422291c5010a450aa6013978f0551016e8a2805b1f9e03ac83e456f8c2e5b4ca01456b9cc21d3c43f88d505ed14a626884cd1bf5149627d865e8a4716fc6f2451989f623fa057c0af0e32125a28bd45b0cc6007227cc7b12a1513de2918528889f030c22742cfa34e0b3c88c44f5a8b613c6278918b234210648bf44f189e21094218917889e3462420d917c89db542c273c5e70f62537473d44e5a342159488944e38156033c27080f11052) (ReplayFast.packedGroup 6 0x75a160c1231cfd0ab6091808b05820ab473f80030fb2171c3d6819f059a566c3d98f388583048c1b583cf055b068c73f412386d6048c15684450ff50ab6001801509fe0a9415087d90a02030c0ebc9a11d49048e00187d90246034c27f94b28247005404580830077000c3ec85cb08c61714224846109f611543d680d30272048c01d8ed681af201c06b403b800a01fc78d89051e423cb4351803b0d824d92091c7d90f5a3a4c73c87f701ad022e1b5808b00160b02045c003000a0dc404582c903ae13fc09182ed055a034a0ebc08b06d61f640eb42c986d61e0c160d5450ff5075e3fd9549055a52ca091c2a1000613fc19380150fb2030c1528501134239d475784351d55022e045942b047a0bd2045c015000a0dc400c823d05ea0b9c0cf854d1a49005600180152ab60b0400180152ab617ac0eb87d9011603bc12884ff010639fc150934c81171f64005808b04a1005600185eb24f60dac2fc814905ba005409185b90b8a0b0418587890006052416442c180061f64160430b80060b742e285b908d20dac2f5927b0bf200540a481d70fb20c2c09d84ff063e4d343ec82a102750c7e00182dd0b8a0ab216ec003029217ac0eb927b008a17cc1b587d926ea07bc16e85bf09f61eb423480d31e721bcc185c1451de10b7600185eb24f605242d1880d0593000c3ec82ad058311c430342ad810639fa0f0c9af0005073ea8c8002836745b4884856322d105fea87817e830711bc156417f852e0a54128416b897a3f648c4841d22f9057e14d80e0829b020c26180f881df0e5ca6b80a5054a01cc017829f01ea025c06683b3066a03bc414882b251e21bcb278cc51c72053471f4097854a00bc0e8813a8117149c017809703be0e5ca6b80a500e603d404580cd1c025a32045c097024a074401781df072e11c4afa808a8277202c63f408b83a20e5c04b80f5053204940b794d7054a01cc7e2808b0f9a1d6430488eb20f1025e1cb861f012d04960a4839682430a64070407380e600bc09082a5039e06ca090c1d125ce029403982a50616057c18f83b305b901ce039814908e101ce30f808300e6025e32185bf0cb901ce293808302ee535ca74804503a206e409080970cc217141e589af00e64d54070813b05125072039c2a50cc6001c40d823f0532258c3ac83db00e5025e04181210a4e01f414c817709f6049400584d903a205bc01794d7014a53a498d816b16f61d2c31686090786078428a80970fea14820b5c0450b8a0ce409d412582fe535a090c52702ee07440b7808329ae53a4022805d0b8a05ac090813b024a13ec0bfc29f2f1105ae293817703a205bc02e865502490486a7481210106149c0bb81d102de01742e282a500fa0e4c0b5851b259e0f3c2b983bb07b505aea7494d7008a187c1c981b9024a0f3c1b58601053e104a092c52702ee07440b78663005e077c00381330532443c07596d880bb01f40c0817f0e5100be15284c92a6e4b8401784ad0cc2543c059852700ba0eec0e8810387b61d640708963211d0176aab862b07261fac081854d0fb206e4b8c837905320b22017c3931cbe0a9426481492aae4b84a8797890c560e4cb31809b2a6e1e84a969709091211c405287eb0fb207441e381b9020605ac160837907460eec1e5930901ea00bcb398183024a01742b98241101a258c039405d8c12017436741838992204433081830c5a136430480cd1d8d00be017854d08d24be400e42ddad8e0b721bec61d0cb10cd670095c08663133437442b581065852151d6f92c11095e20985788407258c8184115866e00f4198406b856a095c0b1806b0b7a53842818509041e0cd4286406b856a058c08a82030b820524a8584f900d606b422984e70f865d4498642038546142208ac2b502c6080c284837d02290ad6a8f83a70a1a095c26482b5041e14442de86230c150e9ea8f8396866b0cd41be81ac872f0a94264437d866a3f9c11887a886630b0c22386fe85ff4fcc0d242c58872107c1c18ff2858700f49694257866e095c15a81630b7a0b0c11881ac8587095c0b187a9062e1f043e185bd058654342f282c50b7a1f0438693872e3a13c2162d2ed058a1322161c1630b7a24040d64257a9c2095a02cd2ed00b2129c282425784ae0cc437a87ac84af095c2e0940e84af17040b184ec84071704276410b934232c40548be881735474999408992c6424202cc61d0cd1008e88691130836442a001c4c9054a0e5c15a80890006008c28780b900b21fe41ea862307561a5c054810b040502e628780890006008c1d584c901720b0c1f288a711b20b7428787f90afa0f5475885f681730a6c2644089872e143415a86230216132448a80230112147c287820301720a6c1d580590586095cb0c40b9a9e202e2164c66704a50ad626482a3854a04520ffc5a50c22044c2858639036205141db87cf2f5a2c9c4fc884d109e1edc41788e701c6205c072852d031a15b40ff86a1006e107421988130f3d0a3e1db8534839b16fc2e582c705e6181c2e580d31d62052c2e580d30abe171400581b72d5e5474396939906ba0d6c107871123ca1934322957d290650c422d87850eba0a34154831b13e106de1638606822b000c011850f036e147c2ad81cd036e000c17f8115051e04e4abf82f30b4a0ad2147c55b022a0c941be850d1d6218ac1d0810b0fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x185c6884055a302020c02a40fb8aa21ee202ac43b087a015492e80fb10be2b4425590cd01ce417a07dc43d0876015492e8f951e5e104407d83a30a22180424e859b07f6003c0068a0a81f71ef498091fd04b2417c208855f1f2a3cbc173849d0c0216142c391b5226e0c04137886710724ef40739101219a01340eb82ee80ab10ec79786230b7e18ac321855f07aa15fc2c0946d236a44d48a297a32602015434d91f5060209bc4328867264a20e410493bd029e0af487f80fb13ad190e79786230b7e18ac9ca91f515a25f7c9d49479218a44d48da926704fe0c045af861716d5162698b8589081518ae1d983cb094e4c5c2c4c6750b11188e06983cb07661d5a2dfc30b07ae12742df85030aee187e98b840b00325d8230ec45d13a1048e091900b0876492a30dc61b20161094813461b884e10f492b461986ea0192305c34b1715176e3ee8dbc885710ac6de456b87460b9ca52426d84da15aa2dfc3a307ae14dc2814525a1da439c20d90e482e314940b88435087a45f22cec6d500c915163908c508a071804193800586c60012135c2410641085e135821684fb11143b2827c89f301043b444eda03e49bc2149250885b009c9a2417182e2149205ac0b509f105c68d0817122fd0e0e1be91a10ac2462a1bec545087a10a48c4432988220e8c48442c5870610b20c9c6bd058a1af40c98ff7082e4002166c2cd0b7d081e17694090fcd06f60de824102d506f611f8241035e502426486d3009a5dd428181df0da20a6410381bd07b60ca2195c3db203a158480342078da6001a0dec78306d5064e35e8423085e48920aec3b308220b9c19340d992c6176a05ac0b5243e106490440b58802106c305408d81c20f6c4b1906b2156427c19590d4805310441d9808d0126064c0ae80b5097200a422a83fd259a19d4207829901c20f6c4b190c0816b064c049808d07660fec1fc859d06f900a60ae80870326024c046841108aa05444e8952507fa51b424082e70cea1fec244840f04b212740de80292b92462c8c79143231a081c8244029805202d406c82a682bb024c1d9815d09d913e630c920e883f024c1d984f08327090404983b3000313c411c8231047a024c04384110766157ca37861b032614341529629053203844b194dd081e0f6cbad90ab21b2429486d8001213d064e04994dd047a064c0ca83b309f1064e04683b3082206a43788587032612e43fd81be843331bc6c48e472de638920c9c4110766086430d809300fa064c286840f2eb6107a30dc093076610442888091032a1b6227bc4e11c69107e27b841e8c33480c218920c8c1311642e2403980725342198c63f0661138e1d484e3176637ea271c4e31c6a2ff42fcc38102b1138e1d48bb2883f31bc7018c0509c638921c1c383086e17e21c1c609083e0e0c91346098c1248ba305d207084a480a2fbc5f718a10eb61d68c7e8c13106492145f9885a1094218922288d711ac0b541bf85ce06fc96144df83d6233446b928f1092137a2fbcdaf17be138c6de45ed8ffa38722efc41100ca0b0c4b845d98a2202422e5c9a10a01171e03282c3114117161d9836a8b830a7c39d44d5882214f216ec4d50b82107c16e45c1a40a106490545bfa2fa462420b919489ab48349098417240d10b6216922d244a108491c442d885a490420d925a885b105c216924c86fb1684288819509a9000e1be800280b3016400140b98172000a047c08f000503ce07980028b7b4bc400145b98ea2000a0e6c1cd000505260a4800289db13b400145a1af7e000a27cc4f90005148e29180028a33146400144d589aa000a26dc4db0005024604880028b3316840014407880e000a06fc0df000501e603c800288e711cc001405180a2000a0fac1f50005101620280028b2f223400145598ab2000a2c1d52300050b5616a8002826304c400145798bda000a1dac3b5000515ce3df8002843f087c001420b8416000a2b6c7f30005019e033800284f709ec001456b8ef2000a2b3d5310005156e37a80028a9f1c5400145438e22000a2a0c747000514d6a858002816302c4001413f827e000a1a2c345000501c6038800284330864001452d8cf6000a293c6710005147e5bd80028a1f1b9c001450d9022000a009c0130005046608c80028327064c00145098d3a000a281c7c70005029e053800289ff3b6c00144fb9ce2000a1a3c3470005139ea74800289af5f1c00144c98d6e000a25ed62f000512e6b0d8002895b589400144a7ab86000a244c65b000511c6aa7800288df54740014463a9aa000a230d4d70005116e9f7800288ab53840014453aa0e000a224d5010005111ea3f8002888b4f9c001441da762000a0f8c1f100051046321800287af195400143d58b72000a1e5c5c700050f262e280028767170400143a78b7e000a1d1c61900050e5e2e5800287271914001437589fe000a1b8c4fb00050dae3308002866b197c00143278cba000a18fc65900050c2e32b800285eb187c00142ed8c3a000a173c61b00050b761c19202859b0b348c3841922f50b3620f838322f10b26320863f1c590b061a58b6c855b1f4400141d78cea0ff2091c4210852405a045ce6f0f76367a01dc0030be617ac002865c802b5c7426b400582460dac00283cf047a39fa002c2c100061f6400a808b00761fec27f8501055a00141ba871b0f56) (ReplayFast.packedGroup 6 0xf2c0bb8393066a0a9417682e705e603744e884af00a2063c016812304fe0b0206ec04904d6015a024c0012f52012201cc36b054a0f2c01c80dd00020bcc1738335023617242154039807209041b5803902ee014402b80dd80720004bd4403980720dac024c0010c56108201cc36b079600040bb832100924a7c1fe946d100a001c06e9191230e450c10881a30336067c8b4830121ce0bec01c40dd86d60c842b58001079601241fe8805000e4a7ca09847b0ad20c040ce819b033203741088647232e4674a518fd683270fec26d880507be0072035c4cd0855000620883b3097211541a2800107ee19d41fc800d261a0d14035800107ee24cc1d983b48003064c1d98345000205c2094c129190900060c983b3068a00020c9c783032e0d141d981b5049a064c98e93d704160ecc20885410f3606b419e9750849b0d140da83b323820b320dac3b3049a0ec4162419787660e8c2888555068a01ac208819705c21e2cb54419787660d1420881b50a1a065a0dac5d90b420f7c0c141978766176409683a30a2215540cb834500d61044207930d0ba6093400b816111460dd40da93890f4a16121d8c4010051041610883b080af041402b43e586ea0ecc179839707ca0d2c21543e5a09245e48c6848f0a01099682390490836413a123c397076618acbd4821e8007000c21781fd854a36f208cc5a507cd000e08c800301a504662178dfb068a1342001c3e5078e07f42178dfb09a2319c1c981190856091c3ea842f09b211bc291800305e6167c31c82651b4e36d41f384b284cb18e43ea8dfb1c4a0f9cb5641fd848e2ff46fd842f04ca18542378641198607f4213c29b1a210996132842a87cb091c5fe4265854a10ba123c24709b20bd400984d11bf5091e21782a51b7a11a426c842701a606e421783ab08725e4c426928f10de229c6fd87f91c761f6423783a12a6e330c38580ad06fe5864ab6826507ca176c6888247134a354221cc50f18cd10de40d8006885f10bc27984f6885f38542758dfa884f082c00d44238a261e2c2ac42118422108c21d918a88431d3410fc593043e19221d8d1870b9a465a100c3b10401105e7958f17083610d478f874d1cf9053e2658525029e05ec011440380861c721ecc049009a1112180d10d2226108488742ef84620b463d48e5e823f0f54126837107aa05c206ec11f01ba482c21d920e81bb10a42119214811f023cb9a83f8811f5cd49b780dd2a4a023a160c571232210a47f0412382464994813842324ad09fe3f0808a84df1fd471d421f8b2610ec31a42119fb610847ea4209899a130c71a41d79fc21acc7ed400f87ae14dc2a483a326ba16e43f595a306c2003cab98502823f3fbc7f684211fe104163438417085e3f52076ca170b05015617a8334805b0154082802d023e075cbba80491fba466421180ed20b5075e02a8fdd03ae108c213925d0796020c1d183d50c1611ea0ebc02d2319041602a802d020a4014808842120410416082843b0846494a082d2610852491202ac02d1fba01540eb404f800a0c2c1eb9421009a152c255849d0c42140c33c804f020a0ecc28d41d7a31a10a48d5417986ea0c2c1eb83b307960fdc1fc86790cee003c008847f0a36140a02ac055005a189202acfdd005a01548c68427234501563558f2f07ae0c2c02a817707660f2c0288375093a0194108850280ab00149f9817900aa01420bcd3f306160f5c3558f2f06ea12744a680650ba21a042b981fb02f252ca0a7c0d306ea205205fc47b058e0b0202ac23f08bd013e02681051dde5e12016c02d009e3f7421a91aa809f5ea420886d505de4c7479786af009e0c9c2bb833500ca013c00685030542104a027c2f505ce02fa01ac4d10a0100b60a78035009e01540eb821f260247fc797827f0c565f7c9d49139236a0c04137886510ce4c9441c82d10abe10442bb83d5277a12c4a36910320c6479ca13802d0d2619d4104930d057a168a168c27f1e5e16fc9308ad101d6434a13fd30123fe0b9c797926d0872498424e827f236a0b44894847b0aca44e2168c6cd1e5e157c20886010b0e44e4180826f10ce20e448593bd07b2440ca049272843f075c0a78035009e3cbcbd4931d001a5dd42cc849d0839075e01a923d0daa053c30c8035247a1b5417790b700aa03ac918414f806a013c797918101f7217c20880fb043e003c006930d141619d41fb853d0ad9013e7ce8f750d56013a02ac0351ff6408435586d500aa57a41fd40558daa1aac7478f2f2f524c74177800d1f7a0ff42cc849d094640440748fb8806b3cbc02a8ffb1d1e00d480d84372022053c81594091f860b44173849d04fe4c048da8feb03ae157c20886010b0e22d47e642d18d6a063c1fd800f001a217c50584d4829f00d480d843720223a3c797814f236a162c13f86df29fe03ec986800d043d09fe173849d0d29053e01a901b086e40447478f2f0f0e053c173849d26023fac0eb855f082218042c3855d1f99075e23d91290aca3f320a7ce8f1e5e24647f287bd0a3a0b447e1885f082203ea01ac14f0b0200d4a1081790c4500d60a783d528da3f9434d85811f9a15fc8da85770822157c7478f2f09623ee498080351fd609bc432932504120af42ae902b27d6100a0a7cf2f272a3fac42f85bf20222b447de97df275251e47e691b520520c0413f84c51b06)) (q (ReplayFast.packedGroup 6 0x6b40ab81af03ea02e420880f3018601142098021299d03ce2ad83b30002024c0d781ad02c2050408681f5017258a420882d508c203cc2958507087e26ac1db86410c025ebc0f1860302be0712079c29901c21aba015c02b0ab603cc0148401076610441d1806f0a22280c2d0819511f503ce01580290802107c0ae860913a100ae19f802a81b730643fa8c1a805705740158001076603cc03780db035e11cc0c1949d2f7900ae079800107660af40d696290b2255241dd96a701c200aa079c455076606b40b181af0292040409e804d0096060c2c380f281f70f6c84740f38822091414c87d681b7141416d40b98bd600ec24440b7897a258c86a40b59afa1eec70e407180020f6a037c001122a01bc19d825080df0f2c48a812d00024a94128954906ca08e424d400383fa38f43fc8e3b08de330c1d58001171600240018c670a1e2ff405486971aa216f40a5870b1bf607cc21340038ff238ec2378cc305da0eac0008b8b0012000c5fe80a90ace1a5c7158d5103fe2454712400383b61fe471d846f19863ac46fd8003015a124414d896280db0604036910906d611340d985a105e6135c11882d1035501b603682e7097e06040bb806f08220c7c07493a1008223f43b480192e1645a477784192e2501be23d945b06d6568412080b480db060425f817700da03a417982a508a501b60c089d1001606040bb82dd00da23f49d0402b8eb2258c1ed8fbf2156433c86d85fd2149002e282800986ea002c00080d30106036c01584fb01b600ac004829b00e1002605b800905362e0a004c0b70002036c015803b072606ec1ba8009054203ca004c2f500de002413e9282816f000406d802b05ea0e4c1ba84ff088e2c2422d80710782011405c80b705421a3205bc03b05ea06ec05b8256817313ec06d406780ce01041ef97c5088d00ae00580010f061df43c082a5005608f411c829b02b602e4000800b06ea1c6c06d8393064e07b422d81f107460f7c1b283c113a20b943f781668173036c1c980010016100c0f6845b03e25f7c1ef836507820b943f784ca80570a6c015830b000a002c3c082a501b60e4c0dd800106ea02e42e882a101f64bb42dc835b03e2373429c40b980560a941ba80b9054203ee061810a8173036cabf83d506160a943c0878300020dd4069800b0b7216f414e87972afa0d042d5979103b100ae00580db0efa1e0c0dd837509b206d407d81e90172057c14b820b0422034407b882b1fbe20bc3a7883d0055084668380ab1785082e6fe80ab17fd03ee152820b01f6030c2378dd8841702e46ec41b586ea0a940da886303d3002c1ba878301b606ec0f441b580160dd406d81bb0f061fe40da81e984ea03ea0dac2a10819057e0af89a101522fd20afc9a11975047e1c997c5012a07b400c840480770d8c01d410b8b963eb207dcfb71f6a39d421284311f6203ec7d740db8536258c000837501a6042c06d800b0106136407b882911b2321c62e857d186d042e63380db801600041ba80d30106036c26c82a502aa042c290811f176603dc6e08dff1a2a331441580ad06fe122c437953b08da38fa08fc2a502aa00041ba80d30016020c26c846f176610aa085c641054a0554000837501a6002c26c89630569036e4b180da81d30f5419440db81b600041ba80d30016136404182a109d2042c15281551765036e070800106ea034c0058083205e1c6c7dd405f8a22177c08f403788a2117423383c9001600043af81b5043a017c825919722f6461c34c80370d821054491892125d64c943ad843327ea02b48ac95e3045a451202fc001043a1fbc3af80e9209e411c82486990d8210544918921264a1d6c9a493f500be410c8178221045a036c82091db206503a607481e902be422a0f4c75f03d245e42a382310d86455a0f4c75f0d82151c0af9082836b459c8b7904522d656dc8b441ababea10220ccc7b30e6a1bca0cbcbd30152326a0c9c07925f201dc18d418f874a4aba0bcc179031e364482c418f8ac213720bcd03f20c2158c82e404998ce138462e4039975a58ec6134001868a063c01c8049000a0c2c1eb83cb00020dd40bc862b082e0ba20bcc0390002006c1ba827500721e0415281930092000400d8375032e4ccc1f2804900720dd40bc891906c20dcc3d541978072063c02482651d4205e20c9c049031e00e4002830b07ae0f2c000801b06ea11bc31380b901861e04976836105d209920c7c7830071012601c8783000200e4024837510be516c0b84049800214c4278803906ea0004024804313a20e8c0c985ef064d01260008049072614340ef84490cc6046e1c180dc80930004298803906ea060c48c8001003601246fd8c6717fa0a9430a80ab1b7a5dfc41f928f2d1a18a42d68d10809300e41ba818312321364000834b054a046c6d78c5d2d3e033c42880491c3a206406e87bb05ee35f43a785ad1a09046e000801b054a060c1f0811b175a314430a80ab04ba5ab208dc34b030600e41ba8001019e2b1c024814102be17a206ec61b09d9012648c88050cc628342d683372d0a06aa01cc36b00020374152844905e601241e580390b92150c08d83210b2e1dfc091c1e91bf50376000866301ba000402483cb0072150c15282f30236165c02b819b0a520f4208dc11b0c3a0d4417384ba82375d8c08297352ee9037600086630092) (q (ReplayFast.packedGroup 6 0x13c419b95a1040e06a203ac0150002094202cc2410052516c00a82f3003a00ac00a800100b24f44ad086b104a101660d1819f0796013c014802b008a516c1738015029201f4000825100b201d41cd80070a4a206c365857b04321ff408b8d6880eb005400080290056011412883cb05ce160c040957d082e01d2040c001005200ac02282e70796005412892ed093e02040d1819f04720b92040c58307ae0dbc159957d00e901661df83170dee0c5411282b900b10116022802b86d60f2c00a8029000200ac1b5874d072e09aa027c029009d01d697687eb0a0a01643c6809e80530ecc014853508021652027c09300ea0cdc18c80750002024c08a804f066e06a41b584d9002a0bcc0a4807d036613c4ad094090b720b3c153823104721ea41b681f728fa09dc16580a51ace0a8c5e64075809e005417980930a2d013e00a82f3029201f4000804f0892198c0038653103615ec2fc8251017a02d2027c04f0616067c1e58015000201d43318251054e0e7c3bd89b90fd501d602784d9034601f411883170101013e049874d04d60f2c00a800100574f441a880218b72094200ac001002a00841cb804f0056037412086048057028c03a8021002a00ac03e819b09ae0bbc26c8081945e0144753863b059101466398215190d00ae01083d70616013c051839707960054000802b0b564e545688505082e5f7c9d49479094e187c18b80070cfe140c04f881b013a11e2015c02109b2028c0928075072e0054000806505864d0c11d8233000e0a7c015881b0af60144064808103be022c95b8342810309ec0704051824a008400a857b01ea0a7c340830b0146012c1e58001097a1a3c02884c908e217fcabe809f0936047428d40519036077c04583430ade04ea027c0a300ea00841cb83cb000205dc046803b06160f5c05b804f00ca4d0c028977527e608cc34080f5093a06945c1935f0d1e1802027c02107960e5c046848d08e2028c02580df0f5a02dc016830b002a11ec12c81250002075c027844909ae5f7c14f80870b52020406b80a9024e0682027c02107960e5c046848d08e2028c02580df0f5a02dc016825900ea00040738361009e0694bef80e101b1039e01083cb072e023424684710146012c06f87ad016e00b412c8075002a00041e78fe706d2013c0d294372fbe036206fc38f055503660eb85a901ce173a05bc02107960e5c046848d08e201d4000819b02a24d449e884d701c2508c1ed80b7236e1acc8d8408d80420f2c1cb946d014601d41e3800102ee036417383350eb20e4c06f819f02a2023206fc0f300420e5c31580a301bd03ce0bb802107960e5c06c82e7066a0e4c31580a3002a00040cd810505865dd4119802b1429037e17f810481bb015c2ce821e81b3014430e8623020902de3ac83db016d02e61238104814700840008075033a135c081409f87ae127c2814087a35a464421481d68103198c3d6881b038e49d4816842924b101d613c80f4804300841b5406f850a306a023c42f05ce0c7a010c0470042005423895a10482024c27a40478042024c023404b86ba5b82023c045080e012c0228047002a0084a2d81df02420a6406c802102420a6400092cd002a516c02583f3095651b424e8231053e2014010833f078e00040bb8075032a0232023c0150042012ca2d80470892048414c800100de258c8428425211501be3ac896307b6433a023c04700960a640374075810205e2037c02104620054a2d80010eb2198c3724047802a0084025804528b6077c19f83c7000205dc03a8047010e010c49b806f02f2065414c8759080e0232043c021002a13d2023c021002a516c025833f0cc61f141dc84f10572010c1fe8231008e108a03ac045002a077c03a8087024211243314087809601140528021002a077c03a945b067e0004278804307fa1274254809f01465054010870904e2108c043812a813f0d9c1af83ce80eb0a7c00a802128b6012c03a84f1093a08c4040c0210086005400d8071014a0054010801b067e007439f8069032e0ee450c9475130d01d6203812080e333840548c1a80970904010404580021412010c33f0096005400d8021035e06b4080912903065024026806f008a008400a804b035a44a40c181af0a7e00041408505009a01bc17384a908f600ec0808177053209143ac8075044e11f406e839300e20cac0708963218216d4867406f8d7251b403794b480970084025828106e2060c040806f06765524a4e88f72f1502062bc809f0892135c25e83bd095a054c04080b905322e0a05cc02100960a041b8803b0306005400d83ff027a19e40d781070799027e010804b05020dc400a801b00020a7c14c80c326660f6c3ac80e10405012e19f804a8103027c14480de8097005497b801b004206bc0d6810100ee02040158175077a12b4aa4813d00960912015c3b906260d747f34021804200ac14c800102ee1d641ed91a5000e3f7c2da918e805700acaa68449002a0dac00d87b500020b0c1b8829901c20a7c07a80c30e761abc295843f2aa6131a015c0150cc50086010844b06d5008636a800100c9005600083b3005600542ef85c700ca161c0de40158056156c1d98021074601bc20e85110896115c00a82ad0f160d1a010c33f00410116bde813c804300040fa855b0b820a7c01085e70a6900862e283b30126) (ReplayFast.packedGroup 6 0x104417983930bde0daca9b859f08861174128829b039a08bc070807b018e0b641a09127021a0f8c1bb8c50802f005c0048018802f005c197800d0822179411f822f00320a6c150878506b2518c50b83d324f50066a9b8250802f0e4c2fa85f30bca0d0409f839905ae5bdc0978463002e0b6404d941d04d20f1200bc393002e5c2414983c500c1003611e841105e6179400683d70792006403a81050586027400184cd230d006600c803f001a0f241eb841105e60084015806b07a100ae1e4810500ae08d42a480ec80430f241eb841100f25ea45688617142e00842c18549043d00861c9806b0179006601f800d07920f5c20882f307260d04010891500d657d4887400d807e10441c9802b01160dac004807f0032094403c840b262e2454006834102e2576c50b87e880ff0dac004808b005600fc28e841105e60e4c1b880d3000e09441d68915028a0d0400e84e51f8a0bc403c84410d7e01fc883910b01fe513a045c36b082217942f7808b29fe1b7c22094310aa9022e2088009282a198c184802b007e0e4c0c1801906e20fc40d3940704a22454b158583026a0d7c1cf93552aa20a9a015c03f082217942f7836b0012022c01594810da64e942aa408b8012112c2ce402b882200aa03bc39312c500fe11f8411072601dc045803f07da44a41408009003101de03b808b87ae0f240454077807e0e4c208816f061a009c03b86b50aa60fec04880d308220e4c17182f305020024128955702da030600385b3106215840c390e680ef10441c980270bde15649c080770502002412889152c564e7a01fc411072617942f78557007e060a048c44106d501b620883930bde02440c48459085901862fa85f30181014e03484d70f3204cc7e2833900b9013e036916c805b1c2c0168e151826336cb18884511a607ac71a402da6661cec0298061010600b465c8bf3071207e408881131a8e2454701402d8e76014c0419333018600b45db80d50a3a18bc088804e81ab5da42db8cc880a74ccc39d870b01860e9c1e4810900a62edc6678cc90c2a142c072884311d2042a029c70b0e760e9c1e481092666030c0298c0901aa3014306850b09e64ccc3858497119a235c469887717fa18dc1a485e306aa0d5c44f40d588ee2ff2029c4f307920e9c30a83892c621cac1318703136e256c0ac883f108a210c018834f0496014c94788d311d2125424b86a50bc2042c1f58e431166584c06a410b8b3e05dc089852f0f2a12644df4109a66632e45f98e091c060e2402086110f2a0abc24c84c9069e351c34b8dae805b268424080c309e61d7c389802d0f4253d40a6882b105e233cb18849507c20b4c60283d508160042016c02d04823a12083c03d0ba1040e05a8e0881fb0a3414592f701e71a0c2608283211d039e17a809e81bf30640898e4c817f412c05f800281bb02ac1118862817f138428040bd92c6421a033c3a700cd02e60018e34812b198c21b4069802a0b1a033c1d104a21c14287405983220bf2026c7fd0eaa0104727404380b2366a020c6db0ca100fe03b93808047120c67e4021807a034c06b814b0c0d003e0078505002212a400c82f30042010c0268165035e2854186811a8043004494f80208033003c1798011004612344fb801900860134013817c8047003c17980110746114c1fa84a900322e5c5cf81a10ffa02fa00cc4bf231246848d1834b06fa1db46328095028a01a4888400f8022003c1048018801f00f42e8800f04a1006617980d7075a051404183010d8e3f5a008c4f1064200f42e88011053e16ac11e8239004620342a6803f00325ef40dc963c80470c842d5823d099600f4163829907ae14940bd802301fa47a436383c12df900fe00283d7007a2034020854d0a765ef42098461070900462d5832107ae00f42e88009047a02e4033811f0022010401f852504ca02f42028b8304a20a4c48a80d706a601c406cc7fd1a7604445ef40d7807a27da05ec4cb03de053c1e089150fdd02e6190823d09960bcc01e85d100121b1c05c802313ee00f4004814502f615142928915070a203205cc0091da2094205bcd690ffa34ea051c9c10b1d027e0048334813b0d2c001408f80120daa046c00509ae0ef46ae8572810f13ac6c14081873a2e5a03ad4ff2752104418f4045808a01961528500808b385470e87f51c3500f6043808107ae01d41cb800100ca1a04176803d079607ec022935f0dae4d0c00a87fb0a0a1ccc0df809f03760da41b992bf021102061cb800100ca1b5c161934300ea0bb4022819d07960ecc00a8081066a099cbba8393054e003450a808f077e0a1a040c001072e020406e408bafbe0412022c001072e020404382c3000e019436b859d022a0ecc00a881b047e08ec019804500b1021e040839707960ecc00a8001010e0c2c045808d013a1414205861f0d0219d404f81fb04a1027673e8f2b086a3c5a046c3970c55022e0438081072e16ac1cb83cb091a0f5c185801500020944282935d0d6216f424e85fb0cd5021e1cb80b90103066c01440599b421ff46b9404f89e602acb7c96de808b0bec17c9106805700741794029809e00a41c9891a805300ac014807d09b20dc400a8149000217dc27183ac805300ac01d804f0052011402c808107ae0f2c331822b2c3a1e440df408180b200a4015945b00ea00a400082c30cc6)))) (q (q (ReplayFast.packedGroup 6 0x2a41c4883280331044001801b001a008c5f080170bca00646d984df0e161c3c75b8ddc80470a4c00b83a90822000c00d800d00e25b1a00bc4110006006c006803d0002375c60b83a907025a7cb60884d1c2a20bc00c8cdd0152585c19880171c95006600180010e5d005e1b8896c801b0034007c003000238d43fe8dbc801b0edcb27884f102e214440c80cf00060004316800d0162003c9718e150ffa36ba007c003019e0edcb2788511032213c40b800d0162024c01e836b09b2104400d80010e86025470a8337052606b44d0814106990036001803d06d61364000841105e618b41a58465099e1fc43a185e10aea02540a08337005206b2001c003053600aa001c07708220bcc0078033028a005c0158003001200640068393210e41b426682a10536008c047803f211e24bc3bb82a90b7a00dcbb1402380560a8400b8023194e1fe466f40238066003c00b95c110a221f40158003076e1044179803f2722008a01fc3b70fe21d3c593829b19fa346424184ef130500ce01580190006002484384cd039a0daa015c019002e003c20882f3072600ac0b786630092018c021402b809200ac0078017076e00cc42989610d0a0f6c0078017076e00ac019885312c2104417989f7164e1a143a08251003200341df803f05220d7ca3a858329024204845876713ba0e2a01fc03f00560c3c003403f88220bcc00789f7028a00648364033801e005c1db84112c8a0bca015c019001e005c1db800d08220e4c31687b5005601e418b80cb11f2040415b8313077e0f6c4b190ab20d60a9c12889f7030a1ccc21796148057005c20882f30f6a003c1db862d00560504019804903ce00fc4288741103227dc02b8dd509de1d846b14057802e10441798019001e1ff46de84eb0cda11946d78371210d012600b800f0726033c2ee87fd1c6900fe00b87f10032423a019c41105e600641c9875907b6258c86082a704a2158439990cf085e0f5c843402b88220bcc3da8019001a0e4cab0875907b6258c0158569218100ae1c9875907b6258c83c4019872603841458019001a10441c982e3062e0e4c070829b003210441c982e30192005c007800d05e65704429896100562e5c0a3881b2fc244ba015c00f002e0edc20887fd13b636f43a18684803310441c982e32e6a03840068663100a0efc14d801927061ea4b6885c30da60a4c10989a913465b5433f85f104a21fa42c187390a3255f200cc3930516038200bcddb00562e7c006800f002e0ea420882f32f264a3c4538003019e00cc1928d6905622144416884d05423384b078e1d00320a6c6964019905e000c0a58e6f2c76086c1cc80091d1209243a080190e161e1449c86fd04765e7a00cc39910de5c3c13080a50c1e0062019d61900630a84670402b802e000c0078b9f08220bcc0a2800d072605bc6ed9793251e368445380cf06465c8c838824f19c1005e0078b9f08220bcc0a2800d072600ac00b816f1bb63b0c6d0402b87260086290875901c203ea00bc017001e2e7c20882f3028a17d42f98ddb07525e4c19288511c7a39ac6b4882d019e13ac3b092b101ee0d343da818b014a01c441d8019a4fa393a00bc00f173e104417981450be2006400b87b5052600846eb8cab1b8213ac067834d00b2218405280ad0106142c6d985191b8d00861d49793251e229cb0c8ce080332e7c007841105e616946ed8e6b100639bc27786311ad1005e1df800d08220e4c11095610ec251d4189802705c60a4415b8293259a16343c482130065003e1c98c87072631440078393082217cc02887fd18fe00241b580171da2555c1d092e11d323ac404c81c9009202f200bc3930ff23212007c39318a22d143ea800d08220bcc5d687fd18fe00241c9841100a2319c1b5800f0792020c26685c91fae44a42dd400f870206c41c98c670c5a31bc28596f1008221243ca960d18ba083c094400d87260c740068017004231bc015800f175a31441d581d2801f008400c800f07260734242402b8726321c010c0190b3e005c006831d08220bcc0108b9f028a376c60d8b691c9d008600c800f002e003420882f3076e1cfc2cf831d0042584cba4928f114e0f743fe87f92c32020406f846f19360cbc4074021839a035a00cc36b047a0084007837101a600241c98017001a10441798019004e05bc171830d02da3c8c0604021801e0dc40048393002e0034208844d003205bc1838305061a064c33a86810bea179412885ff042e07ea00cc1a704a204e416f8498801f003420885d1001e5ea4a2d858902e1003e00c8009082200342e8839305e6003c12182c302d6007401397748033104400685d106d5005e208800d002e174400c8251001200842c483ae804310442e8823d08d60a041ec97748033023c1b5955508a5005e0068019002e4b04250401780320a8400680170032002437e802106d60e4c37e800300121d7c18e84110eee08f414d822f046e03cc24383e312c6016c22188991f7641fc841803109c21b0c1814021872617949aa97351dde5954b86401984a2005c006841107264b04b1592e106822764b39957d26aa4c4ca188c0b2ce9005e0068017003209440068017003210441c9802702de0b8c18e82f300120dac197829b039a1eb49ba81cf06f606640444019adee276200bc01706e217942f884bb017602cc25a83ef063a) (q (ReplayFast.packedGroup 6 0xf404a803303ea020c04580f903f220b40868113115a04c40c78d88812b00840478023804613ea01ec1f501161ccc1768021001202e4029807d0096020c1bf803d01ee03e406880a900ba149c024403d80a620b4456818f2afe017a010c0210172014c02a863f019e0ea401e873303ea012c0458331056a02a403e8149009100f602980b92d3e214440c882d109a20bc067863f00865ab4971804900e605fcb07804a80430bb4010800b807e00f41d3800a80b3319c62e8c270e062eb2010c2ed03ea022c0438013002e18fc06782b5011200f200bcdbd0ffa38f2009c3a9076e376a000c2ed04f6000426c808b0102004c399801700b10006017827b08e21c2c00a800101720164024807d00aa00a426f80cf123a010c428873303ea20b40258083015203c2000c27b00021ccc00b81f50e6600bc13d84c90f2a11c43858015004202545fe8b3518362eb41db8641019e0ad204ac09516a6330c6138ce1199224743a186130c22044c1068a01109902560548389013200ec5a2809518dd02665c58e25012b020c08981f880770e2405482eb0ba9005e71580171cb631cc66783b70ba90006238870b04f60bb4000800b00760e9c01e403b9c56005c63984df1c11000600a80d3005e09ec23882ed0076000414a89630cc9024e431808f0ffa0aea048c2ed0079023e3aa8048811b5814a6f81ea805b20b40a64001800200b2045c001041101be000806e8113000406b408780020eb2040c001085d01fe000813a80fb00045cb407b80020e2a03cc001028501de000864e8007000c4a6407580021a7a039c00107b501b6000825080d7000439240678006147a032c0030a71018e001968280c3000cb2c405f8002366a02ec0011a51016e0008e6880b3000472a40578002391a02ac00118fd014e0008dd480a300046b1404f80061802025c00119b501260008c12808f00043ac40438002385201fc003066900f600183268077000c18f40378002000c26c8046806b2ff4b7f8bf2806702a403887fd194d00c61b880828057000439d80c32666414200dc00118fe391c609801b1cd500a60008e6a804f01cc9bb84e68047000403340218002000c00a83d501d2144420e935d00bd007e2d281dc803b06ec0464019800a15ca00bc4691811003e1768eb6801b1e340e14009807a1422003c03b03c10006001800900aa003c152800116e6003c1528bdf000e0a94007800d1bb1001e00782a5002e0f740018009001a003c1528001002e1f4c8518007066a0b9c03281370156412c01a854f1bb6370c0ef86390231001e004800d000e003c1528d73000200643bd8003066a329c17380a903c9006609c832d0f5a1ecc87940178746005a007c019078e007400784fc803b000c00680190012015460c4019800607041e3800d00120cd4173849301ba0a8406180be800f0a940048001000e2dcc6ed800f0e7e0bcc20e8dc3002e0b9c4318daf0a9e020c16984d10031001e00680011322000c00480550012001c2a78009000e10742af800d0106005c1738501006a037413682d3003307548bd40178006027a003c2f1001a00040ef86630e7e16bc4f880070646003c2bd873d0061003e00180e6801b000c004852c8007000c0068411002e077c1ca8e5e801b104400b8e2b001e10442f2801708f61c2c23481df001a0e4c3cc881b0af631cc26f83b7020617543998cce802f000c152800d0822000c0348393002e0f5c39f8023003e1e643318019003a44440288d83080212fc56383710169007e010801e8047007c001801508220e4c199816e803f005c1eb8411000601a400a80ef003e008c9d08139021e198c02984f90039008e00180ef07ae13642088069002a0e4c316802702de3c8c1dc818902e60f3c2168391072a0dc407a8ea7089d007e1eb8411000601a400a8393003e009c0b7806d021e4e7a00fc00300960f5c2088069002a17942f7805d009e0fa448982310ed200744cb866280370a3c0ff4017801a000c0348393002e05040a28019003e008c63f84eb00360f44af984711011008e0a08003001a10440348393282a006c01180e1078614548474023800610441dc8021009603f418840218666000a00fc39318cd006e27589308033000c00a8411072604cc3cc4017801a000c00a841107261cfc00b816f012a021c8874017800600542088393002e0b8c00c976301de0a7c154401980060054208839305c60ee42fa85f30be21794216878929a60a7c199801f056e139c154863304620a641898759100a03cc00c825306f20e541b5873708ba59c40914019882216c200bc0171f8a000c19982ee802f0dac208800300d2020c039807d002a0e4c1e4810f0272005c0c2829f0666031415482e32ecd005e001801508220e4c87490dd01d60b8c834400d801a39ac007c2a50005003671e800d09d6000c077800f0822000c0348e5b00e205141a6400f853e000a006c393190d000e1c9800d190e000c3fe800e800700340018001072631fa007c39318a2003600b8003000200343ac839301c2003c00c80cd0e8a423a00cc00f002e00343fe8cfc801f003400180011a52000c0008393002e003428a95c110a2206443e815504a2003c3a7857d272238543998cda802f00341c9800300020082006c00d1c7a1044001801b001a18b4067801709d6008c5f080191956) (ReplayFast.packedGroup 5 0x245402b40158026005c00280332d8d0036004800d0b7a1c2c00b80870056137c01e8dae801b001461f8d511a762f340288d47019e0812004c00505da00240068015003a00ac013801907ba00a41c48ca70e660242014c02b003a136400b8005005100ae002808f17bd009e48a8005001a007426c8017004e376c69d80d9070e00a60058033004600c40fc400b8e66003c0058dae804f245400680170ffa0e046b48111004e1ccc007800b0079009e1c087fd000a003400b803319c207e438180830bda00861e480a6803b13640028053005201241d58381003a015c48a809300a21ccc1b881110096020c05481f8803b014c0028049070200040208795093201ec0e94019800a000404787fd0702393c02681130c221e542dc858309321c2c1cf8d6900663384345834f03950056176803e801b27ac03e40058002157c17a81b9002a074428784fb000a01b4b1595372aae4b8400684a5009d005600a8097010e0056033859f029206e400080150032007403e802900da1f64b1595370042015c05184a500c900863ea800100a65e4c427881700f2017c0a2863b256a09cc6ca87b500a2010c399804b04521d8402e401d80ce005427580010b3e0064067863b03720bd42af806d0112004c3ec962b04be214440c96c7056a02941e4858f021a0034027847509a61d0c0398ddb1c9e13bc2d38b27016e277c6d0401980d2051412f9701004d005605c80171c7a00bc137400b8e160232000c00103be002c0778019017200a431e801500fa016c024838d003a01fc06783b72d8201140fa808b0569007600c805b0092005403e84bd09ae1154064814100ae587c42180e300420e9c0fa80370a66011200cc0950132026c00a801904aa00b400e80450e2600aa00ec2e7080e00fc14c801c805b09546428b45175a00e402c80a9108a07d4016401989d6026404d8015036e01fc1a181bb097a135c1de8391052a11541e7806117063c8c0398047047a0284878919b1fbe00640c391a48137074403f4099853e01d404a80ef013230642ea83b71cdd026627580ef019e1fd495b8c1a812b38ec3fa8e3c8043020c089820d0319002e036800185da000417980210015024e0298043005219bc0284091801e1c2c00b8093012217b46d74091811a07ac1c088d71b8621240724017802e02e201ec5ed0085008e6de80531b5e1c0c65340218042008c04c808f0122025406487330042008c04c9771007a1ff40fa83d5011201c472780830c2212da04ac095013307d4045873305da0084004802316e62f7c6538083071202a40fc810d02620f7204ac2ed004200f400489eb0e660084011977102d2))) (q (ReplayFast.packedGroup 4 0x18dc0048069011612fc1a58007028a033c12f95ff109e1784391400780020d2c0048069097e022c001827b072a321c02a87430402397c6224003801e0b9c006800b0002157c004806900fe06ec26b8407000e00fc1b893210106041c1a58003002209047ea400f800a004c06d80130012003c1de8045001a02ac3818343052a01cc023806320a5004e004800f097a0324006804508ee02040008637000a016c024838d143e02bc03982950095003e022800d001600146428bad00ee0e34046400b8016003604a80b88017033c000800900d2097c42888190016119431d92e3008a0084002800d183639bc00f8e4e801b000431d800900d2097c4288819019e002c002846525c6011401081db003613ac26985d7109a20bc3fa829f1832500c03a400b800a01bc005838d00b61d0c737400b800a0024037800100d2097c426882f2c0a01140058009000201a412f884f102e05140ed80050e861fc400d8021057d002e002800900de0004034825f109a20bc7379609053e01c2004c06d0012021c00b800d00560e1c0098733001e002c38584df0079004e067802b001a000400c8013002a014c02584ef0152022405383308033000431d802b000a0204999802307523b1a006c02b0012021c0068733002e004cb27884d105e005402580512c2e) (q (ReplayFast.packedGroup 3 0x2ff471e87cf03fe2134712882f122a3544088802504b637ec3998cc2800f002400184710e1609ec002800b190e2eb40038733052a317461b861501560212003c009000609ec002800b175a015400384c90f2a00040348c2700b20e24010804118dd002e00280090006002c399800d00d60a645e0400d800e002c010800900061ccc006800100d2097c42688e709921e54238870b0ca200ec664400b8002002403480cf000a000c006825f10a22064238870b00161d0c336803500760a7c65c400d800e002400184710e1609ec0008069000a012400d84df0042010a005c009000611c438580051836137c70e40078002) (ReplayFast.packedGroup 0 0x20014004806900061f7c13d800718ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35078 : (runProg 6 (evenMask 217) (s35078,get4 s35078 0) p35078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h60 h64 h72 h80 h84 h88 h103 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3278 64),Z6849,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4239,Z7630,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z5173,Z1765,Z1765⟩,⟨(R u109 Z2328 109),Z5797,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u8 Z148 8),Z3543,(R (R Z7071 u16 16) u80 80),(R u8 Z148 8)⟩,⟨(R Z1169 u24 24),(R (R Z4542 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1924,Z5308,Z1924,Z1924⟩,⟨(R u113 Z2512 113),Z5980,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3733,Z7273,(R u65 Z434 65)⟩,⟨Z1380,Z4687,Z1380,Z1380⟩,⟨Z2073,(R Z5541 u127 127),Z2073,Z2073⟩,⟨(R u49 Z2682 49),Z6280,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z574,(R Z4092 u103 103),(R (R Z7448 u16 16) u80 80),Z574⟩,⟨(R u29 Z1503 29),Z5023,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2224,(R Z5682 u103 103),Z2224,Z2224⟩,⟨(R u88 Z2882 88),Z6580,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,Z6869,(R u65 Z29 65)⟩,⟨(R u84 Z967 84),Z4351,Z7730,(R u84 Z967 84)⟩,⟨Z1824,Z5213,Z1824,Z1824⟩,⟨(R u109 Z2360 109),(R Z5818 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3595,Z7092,(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z4578 u60 60) u124 124),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1954,Z5457,Z1954,Z1954⟩,⟨(R u49 Z2530 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z491,Z3793,Z7310,Z491⟩,⟨Z1416,(R (R Z4724 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2140,Z5577,Z2140,Z2140⟩,⟨Z2762,(R (R Z6316 u16 16) u80 80),Z2762,Z2762⟩⟩,⟨⟨Z607,Z4138,(R (R Z7468 u16 16) u80 80),Z607⟩,⟨(R u93 Z1536 93),(R Z5056 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2243,(R (R (R Z5706 u60 60) u124 124) u127 127),Z2243,Z2243⟩,⟨(R Z2970 u60 60),Z6668,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,(R (R Z6932 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R Z4418 u127 127),Z7769,(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1845,Z5253,Z1845,Z1845⟩,⟨(R u45 Z2398 45),Z5839,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3647,Z7141,(R Z296 u72 72)⟩,⟨Z1310,(R (R Z4611 u60 60) u124 124),Z1310,Z1310⟩,⟨Z1983,(R Z5484 u103 103),Z1983,Z1983⟩,⟨(R u49 Z2578 49),Z6136,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z512,Z3849,(R (R Z7401 u16 16) u80 80),Z512⟩,⟨(R Z1462 u124 124),Z4931,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2172,(R (R Z5614 u60 60) u124 124),Z2172,Z2172⟩,⟨Z2787,(R (R Z6344 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z671,Z4164,Z7492,Z671⟩,⟨(R u93 Z1591 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2275,(R (R Z5731 u103 103) u127 127),Z2275,Z2275⟩,⟨Z3041,(R (R Z6749 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,Z7020,(R u1 Z102 1)⟩,⟨(R Z1117 u24 24),(R (R Z4503 u60 60) u124 124),Z7803,(R Z1117 u24 24)⟩,⟨Z1861,(R Z5286 u103 103),Z1861,Z1861⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z5865 u127 127),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3688,(R (R Z7189 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1352,(R Z4643 u103 103),Z1352,Z1352⟩,⟨(R u8 Z2034 8),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2616 113),Z6204,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z547,Z3885,(R (R Z7419 u16 16) u80 80),Z547⟩,⟨(R u93 Z1487 93),(R Z4978 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2197,(R Z5646 u127 127),Z2197,Z2197⟩,⟨Z2841,Z6508,Z2841,Z2841⟩⟩,⟨⟨(R Z746 u16 16),Z4202,Z7533,(R Z746 u16 16)⟩,⟨Z1712,(R Z5147 u127 127),Z1712,Z1712⟩,⟨(R u45 Z2306 45),(R Z5762 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3169 64),(R (R Z6790 u16 16) u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3318,Z6853,(R u1 Z11 1)⟩,⟨(R Z907 u20 20),Z4247,Z7691,(R Z907 u20 20)⟩,⟨Z1800,(R (R Z5180 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u45 Z2332 45),(R (R Z5804 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z176,Z3568,(R (R Z7075 u16 16) u80 80),Z176⟩,⟨(R u88 Z1177 88),Z4547,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1936,Z5425,Z1936,Z1936⟩,⟨(R u113 Z2516 113),Z6000,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3739,(R (R Z7296 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1393,(R (R Z4700 u60 60) u124 124),Z1393,Z1393⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5558 u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2731,(R (R Z6296 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z581,(R (R Z4111 u60 60) u124 124),(R (R Z7454 u16 16) u80 80),Z581⟩,⟨(R u29 Z1508 29),(R Z5032 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2231,(R (R Z5690 u60 60) u124 124),Z2231,Z2231⟩,⟨Z2916,Z6596,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,Z6874,(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R (R Z4360 u60 60) u124 124),Z7736,(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1828,Z5220,Z1828,Z1828⟩,⟨(R u109 Z2364 109),(R Z5824 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3615,Z7120,(R u8 Z261 8)⟩,⟨Z1254,Z4583,Z1254,Z1254⟩,⟨Z1962,Z5462,Z1962,Z1962⟩,⟨(R u113 Z2550 113),Z6060,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z498,Z3800,Z7323,Z498⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z4730 u127 127),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2156,(R (R Z5581 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2771,(R (R Z6324 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨(R Z614 u80 80),Z4147,(R (R Z7472 u16 16) u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1556 29),Z5068,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2251,Z5718,Z2251,Z2251⟩,⟨(R Z2993 u124 124),Z6696,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R (R Z6937 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),Z4431,Z7773,(R u29 Z1044 29)⟩,⟨Z1849,Z5259,Z1849,Z1849⟩,⟨Z2435,Z5848,Z2435,Z2435⟩⟩,⟨⟨Z300,Z3653,Z7150,Z300⟩,⟨Z1321,(R Z4619 u127 127),Z1321,Z1321⟩,⟨Z1990,(R (R Z5491 u60 60) u124 124),Z1990,Z1990⟩,⟨(R u49 Z2588 49),Z6153,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z531,Z3857,(R (R Z7405 u16 16) u80 80),Z531⟩,⟨(R u29 Z1471 29),Z4955,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2176,Z5623,Z2176,Z2176⟩,⟨Z2802,Z6412,Z2802,Z2802⟩⟩,⟨⟨(R Z695 u16 16),Z4174,Z7515,(R Z695 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5122,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2283,(R (R Z5740 u60 60) u124 124),Z2283,Z2283⟩,⟨(R (R Z3048 u124 124) u127 127),Z6770,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R (R Z7038 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u88 Z1124 88),Z4518,Z7809,(R u88 Z1124 88)⟩,⟨Z1865,(R Z5290 u103 103),Z1865,Z1865⟩,⟨(R u49 Z2493 49),(R (R Z5869 u60 60) u124 124),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3710,(R (R Z7194 u16 16) u80 80),(R u8 Z357 8)⟩,⟨Z1356,(R (R Z4648 u103 103) u127 127),Z1356,Z1356⟩,⟨(R u8 Z2039 8),(R (R Z5518 u60 60) u124 124),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2649 u60 60),Z6220,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z557,Z4052,(R (R Z7435 u16 16) u80 80),Z557⟩,⟨(R u93 Z1491 93),Z4996,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2209,(R (R (R Z5651 u60 60) u124 124) u127 127),Z2209,Z2209⟩,⟨Z2846,Z6524,Z2846,Z2846⟩⟩,⟨⟨Z768,Z4211,Z7557,Z768⟩,⟨Z1735,(R Z5157 u103 103),Z1735,Z1735⟩,⟨(R u109 Z2315 109),(R (R Z5767 u103 103) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3206 u128 128),Z6810,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,Z6858,(R u65 Z21 65)⟩,⟨(R u84 Z924 84),(R Z4252 u127 127),Z7703,(R u84 Z924 84)⟩,⟨Z1815,(R Z5186 u127 127),Z1815,Z1815⟩,⟨(R u45 Z2336 45),Z5809,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3574,(R (R Z7079 u16 16) u80 80),(R u84 Z183 84)⟩,⟨Z1200,(R Z4552 u127 127),Z1200,Z1200⟩,⟨Z1945,Z5438,Z1945,Z1945⟩,⟨(R u113 Z2521 113),Z6016,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z471,Z3759,(R (R Z7300 u16 16) u80 80),Z471⟩,⟨Z1407,(R Z4707 u127 127),Z1407,Z1407⟩,⟨(R u109 Z2110 109),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2749,(R (R Z6307 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R Z590 u16 16),(R Z4119 u127 127),(R (R Z7458 u16 16) u80 80),(R Z590 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5039 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2235,Z5696,Z2235,Z2235⟩,⟨(R u113 Z2933 113),Z6624,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3399,Z6897,(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4378,Z7743,(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1832,Z5229,Z1832,Z1832⟩,⟨(R u45 Z2384 45),(R Z5830 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z281,Z3620,Z7129,Z281⟩,⟨(R u93 Z1281 93),(R Z4592 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1968,(R Z5473 u103 103),Z1968,Z1968⟩,⟨(R u113 Z2554 113),Z6084,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z503,Z3830,Z7354,Z503⟩,⟨Z1442,Z4910,Z1442,Z1442⟩,⟨Z2160,Z5593,Z2160,Z2160⟩,⟨Z2777,(R (R Z6332 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4154,(R (R Z7479 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),Z5096,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2260,Z5723,Z2260,Z2260⟩,⟨Z2997,Z6722,Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z88,Z3464,(R (R Z6941 u16 16) u80 80),Z88⟩,⟨(R u93 Z1082 93),Z4455,Z7780,(R u93 Z1082 93)⟩,⟨Z1853,(R (R Z5265 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u64 Z2452 64),(R Z5852 u127 127),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u8 Z310 8),Z3674,Z7156,(R u8 Z310 8)⟩,⟨Z1327,(R Z4628 u103 103),Z1327,Z1327⟩,⟨Z2000,(R Z5498 u127 127),Z2000,Z2000⟩,⟨(R u113 Z2602 113),Z6164,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z537,Z3874,(R (R Z7409 u16 16) u80 80),Z537⟩,⟨(R u29 Z1476 29),Z4962,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2180,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2180,Z2180⟩,⟨Z2809,Z6428,Z2809,Z2809⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4180 u60 60) u124 124),Z7519,(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5133,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2292 u124 124),Z5745,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3105,(R (R Z6782 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3530,Z7057,(R u65 Z126 65)⟩,⟨(R u88 Z1134 88),(R Z4523 u103 103),Z7830,(R u88 Z1134 88)⟩,⟨Z1869,Z5299,Z1869,Z1869⟩,⟨(R u49 Z2502 49),Z5874,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3716,(R (R Z7198 u16 16) u80 80),(R (R u8 Z375 8) u16 16)⟩,⟨Z1360,(R (R Z4663 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u8 Z2045 8),(R (R Z5529 u60 60) u124 124),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z6236 u16 16) u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z562,Z4071,(R (R Z7439 u16 16) u80 80),Z562⟩,⟨(R u93 Z1495 93),Z5008,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2213,Z5658,Z2213,Z2213⟩,⟨(R u64 Z2857 64),Z6544,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4219,Z7597,(R Z774 u80 80)⟩,⟨Z1753,Z5161,Z1753,Z1753⟩,⟨(R u109 Z2319 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3216 64),Z6833,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,Z6863,(R u65 Z25 65)⟩,⟨(R Z958 u20 20),Z4334,Z7708,(R Z958 u20 20)⟩,⟨Z1820,(R (R Z5190 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u109 Z2356 109),(R Z5813 u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3585,Z7085,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R Z4560 u103 103),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1949,Z5449,Z1949,Z1949⟩,⟨(R u49 Z2525 49),Z6032,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z483,Z3765,(R (R Z7304 u16 16) u80 80),Z483⟩,⟨Z1411,Z4716,Z1411,Z1411⟩,⟨(R u109 Z2122 109),(R (R Z5569 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2754,(R (R Z6311 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z595,Z4130,(R (R Z7463 u16 16) u80 80),Z595⟩,⟨(R u93 Z1532 93),Z5052,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2239,(R Z5701 u127 127),Z2239,Z2239⟩,⟨Z2956,Z6644,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,Z6922,(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4399,Z7748,(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1836,Z5233,Z1836,Z1836⟩,⟨(R u45 Z2394 45),(R (R Z5834 u103 103) u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z291,Z3641,Z7133,Z291⟩,⟨(R u93 Z1293 93),Z4599,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1973,(R (R Z5478 u60 60) u124 124),Z1973,Z1973⟩,⟨(R u113 Z2558 113),Z6104,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z508,Z3843,Z7383,Z508⟩,⟨(R u84 Z1450 84),Z4923,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2165,Z5604,Z2165,Z2165⟩,⟨Z2783,(R (R Z6340 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4159 u103 103),(R (R Z7484 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5101 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2269,(R Z5727 u103 103),Z2269,Z2269⟩,⟨Z3012,Z6726,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,Z7002,(R u1 Z92 1)⟩,⟨Z1102,(R Z4466 u127 127),Z7794,Z1102⟩,⟨Z1857,Z5280,Z1857,Z1857⟩,⟨(R Z2482 u128 128),(R (R Z5860 u60 60) u124 124),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z343,Z3680,Z7167,Z343⟩,⟨Z1343,(R Z4636 u103 103),Z1343,Z1343⟩,⟨Z2030,(R Z5502 u127 127),Z2030,Z2030⟩,⟨(R u113 Z2612 113),Z6180,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z543,Z3880,(R (R Z7415 u16 16) u80 80),Z543⟩,⟨(R u29 Z1483 29),Z4970,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2185,(R (R Z5640 u60 60) u124 124),Z2185,Z2185⟩,⟨(R (R Z2837 u103 103) u127 127),Z6444,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z722,(R Z4186 u127 127),Z7525,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5141,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2300 45),(R (R Z5750 u60 60) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6786 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,Z7064,(R u65 Z130 65)⟩,⟨Z1148,Z4535,Z1148,Z1148⟩,⟨(R u45 Z1879 45),(R (R Z5304 u60 60) u124 124),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2508 113),Z5964,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3722,Z7206,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1369,Z4679,Z1369,Z1369⟩,⟨Z2051,Z5536,Z2051,Z2051⟩,⟨(R u84 Z2667 84),Z6260,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z567,Z4083,(R (R Z7444 u16 16) u80 80),Z567⟩,⟨(R u93 Z1499 93),(R Z5013 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2219,Z5670,Z2219,Z2219⟩,⟨Z2872,Z6561,Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4224 u103 103),Z7609,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1760,(R Z5166 u103 103),Z1760,Z1760⟩,⟨(R u109 Z2323 109),(R Z5791 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3268 64),Z6842,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3279 64),Z6850,(R u1 Z5 1)⟩,⟨Z883,(R (R Z4242 u60 60) u124 124),Z7688,Z883⟩,⟨Z1770,Z5174,Z1770,Z1770⟩,⟨Z2329,(R (R Z5799 u60 60) u124 124),Z2329,Z2329⟩⟩,⟨⟨(R u8 Z159 8),Z3563,(R (R Z7072 u16 16) u80 80),(R u8 Z159 8)⟩,⟨(R Z1170 u24 24),(R (R Z4543 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1925,(R Z5309 u127 127),Z1925,Z1925⟩,⟨(R u113 Z2513 113),Z5988,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3735,Z7278,(R u65 Z440 65)⟩,⟨Z1383,(R Z4691 u127 127),Z1383,Z1383⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5548 u60 60) u124 124),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2708 113),Z6284,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z575,Z4095,(R (R Z7450 u16 16) u80 80),Z575⟩,⟨(R u29 Z1504 29),Z5024,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2225,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2225,Z2225⟩,⟨(R u88 Z2885 88),Z6584,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,Z6870,(R u65 Z30 65)⟩,⟨Z979,Z4355,Z7733,Z979⟩,⟨Z1825,Z5217,Z1825,Z1825⟩,⟨(R u109 Z2361 109),(R Z5819 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z244,Z3596,Z7096,Z244⟩,⟨(R u88 Z1242 88),(R (R Z4579 u60 60) u124 124),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1957,Z5458,Z1957,Z1957⟩,⟨(R u49 Z2531 49),(R (R Z6043 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z492,Z3794,Z7311,Z492⟩,⟨Z1419,(R (R (R Z4726 u60 60) u124 124) u127 127),Z1419,Z1419⟩,⟨Z2150,(R (R Z5578 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2763,(R (R Z6318 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z611,Z4139,(R (R Z7469 u16 16) u80 80),Z611⟩,⟨Z1553,Z5058,Z1553,Z1553⟩,⟨Z2244,Z5712,Z2244,Z2244⟩,⟨Z2979,Z6676,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,(R (R Z6933 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u84 Z1035 84),Z4422,Z7770,(R u84 Z1035 84)⟩,⟨Z1846,Z5254,Z1846,Z1846⟩,⟨(R u109 Z2409 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3649,Z7143,(R Z297 u72 72)⟩,⟨Z1315,(R (R Z4612 u60 60) u124 124),Z1315,Z1315⟩,⟨Z1984,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1984,Z1984⟩,⟨(R u49 Z2579 49),Z6140,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z518,Z3850,(R (R Z7402 u16 16) u80 80),Z518⟩,⟨(R u29 Z1468 29),Z4933,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2173,Z5615,Z2173,Z2173⟩,⟨Z2795,Z6360,Z2795,Z2795⟩⟩,⟨⟨(R Z692 u16 16),Z4167,Z7495,(R Z692 u16 16)⟩,⟨(R u93 Z1593 93),Z5113,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2277,(R (R Z5735 u60 60) u124 124),Z2277,Z2277⟩,⟨Z3045,Z6759,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3498,Z7022,(R u1 Z103 1)⟩,⟨(R Z1118 u24 24),(R (R Z4504 u60 60) u124 124),Z7805,(R Z1118 u24 24)⟩,⟨Z1862,(R Z5287 u103 103),Z1862,Z1862⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z5866 u60 60) u124 124),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3691,(R (R Z7191 u16 16) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1353,(R Z4644 u103 103),Z1353,Z1353⟩,⟨Z2036,(R Z5508 u127 127),Z2036,Z2036⟩,⟨(R u113 Z2617 113),Z6208,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z548,Z3886,(R (R Z7420 u16 16) u80 80),Z548⟩,⟨(R u93 Z1488 93),Z4980,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2198,(R (R Z5647 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u64 Z2842 64),Z6512,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4203,Z7534,(R Z747 u16 16)⟩,⟨Z1723,Z5148,Z1723,Z1723⟩,⟨(R u45 Z2312 45),(R Z5763 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3183,(R (R Z6791 u16 16) u80 80),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,Z6854,(R u1 Z18 1)⟩,⟨(R u84 Z920 84),Z4248,Z7697,(R u84 Z920 84)⟩,⟨(R Z1812 u103 103),Z5183,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 Z2333 45),(R Z5806 u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3569,(R (R Z7076 u16 16) u80 80),(R u84 Z177 84)⟩,⟨(R u88 Z1180 88),Z4548,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1937,Z5426,Z1937,Z1937⟩,⟨(R u113 Z2517 113),Z6004,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z455,Z3741,(R (R Z7297 u16 16) u80 80),Z455⟩,⟨Z1394,Z4702,Z1394,Z1394⟩,⟨(R u45 Z2084 45),(R Z5560 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2734,(R (R Z6298 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z585,(R (R Z4112 u60 60) u124 124),(R (R Z7455 u16 16) u80 80),Z585⟩,⟨(R u29 Z1509 29),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2232,Z5691,Z2232,Z2232⟩,⟨(R u113 Z2921 113),Z6612,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z35,Z3393,Z6875,Z35⟩,⟨(R u84 Z1017 84),Z4363,Z7738,(R u84 Z1017 84)⟩,⟨Z1829,Z5224,Z1829,Z1829⟩,⟨(R u109 Z2365 109),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3616,Z7124,(R u8 Z262 8)⟩,⟨(R u29 Z1255 29),(R Z4587 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,(R Z5463 u127 127),Z1963,Z1963⟩,⟨(R u113 Z2551 113),Z6064,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z500,Z3813,Z7324,Z500⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z4731 u127 127),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2157,(R (R Z5584 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2772,(R (R Z6326 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z615,Z4148,(R (R Z7474 u16 16) u80 80),Z615⟩,⟨(R u29 Z1557 29),Z5069,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2253,Z5719,Z2253,Z2253⟩,⟨(R Z2994 u124 124),Z6704,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R (R Z6938 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u29 Z1050 29),Z4434,Z7774,(R u29 Z1050 29)⟩,⟨Z1850,(R Z5260 u103 103),Z1850,Z1850⟩,⟨(R u64 Z2441 64),(R Z5849 u127 127),(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨(R u8 Z303 8),Z3656,Z7152,(R u8 Z303 8)⟩,⟨Z1322,(R Z4620 u127 127),Z1322,Z1322⟩,⟨Z1996,Z5492,Z1996,Z1996⟩,⟨(R u49 Z2589 49),Z6154,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z533,Z3861,(R (R Z7406 u16 16) u80 80),Z533⟩,⟨(R u29 Z1472 29),Z4957,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2177,(R Z5626 u103 103),Z2177,Z2177⟩,⟨Z2803,Z6416,Z2803,Z2803⟩⟩,⟨⟨Z696,Z4175,Z7516,Z696⟩,⟨(R u88 Z1637 88),Z5123,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2286,(R Z5742 u127 127),Z2286,Z2286⟩,⟨(R Z3049 u124 124),Z6771,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,Z7049,(R u65 Z117 65)⟩,⟨(R u88 Z1125 88),Z4519,Z7813,(R u88 Z1125 88)⟩,⟨Z1866,(R (R Z5291 u103 103) u127 127),Z1866,Z1866⟩,⟨(R u49 Z2496 49),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3712,(R (R Z7195 u16 16) u80 80),(R u8 Z360 8)⟩,⟨Z1357,Z4655,Z1357,Z1357⟩,⟨(R u8 Z2040 8),(R Z5524 u103 103),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6224,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z559,Z4055,(R (R Z7436 u16 16) u80 80),Z559⟩,⟨(R u93 Z1492 93),(R (R Z4999 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2210,Z5653,Z2210,Z2210⟩,⟨(R u64 Z2848 64),Z6528,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4215,Z7559,(R Z771 u80 80)⟩,⟨Z1736,Z5158,Z1736,Z1736⟩,⟨(R u109 Z2316 109),Z5775,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3207 u128 128),Z6813,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,Z6859,(R u65 Z22 65)⟩,⟨Z934,Z4314,Z7705,Z934⟩,⟨(R Z1817 u103 103),(R (R Z5187 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 Z2337 45),(R Z5810 u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3575,(R (R Z7080 u16 16) u80 80),(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4555,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1946,Z5439,Z1946,Z1946⟩,⟨Z2522,Z6020,Z2522,Z2522⟩⟩,⟨⟨Z472,Z3761,(R (R Z7301 u16 16) u80 80),Z472⟩,⟨Z1408,(R (R Z4710 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u109 Z2115 109),(R Z5564 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2750,(R (R Z6308 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R Z591 u16 16),Z4122,(R (R Z7459 u16 16) u80 80),(R Z591 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5044 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2236,(R Z5697 u127 127),Z2236,Z2236⟩,⟨(R u113 Z2934 113),Z6632,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3410,(R (R Z6902 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4386,Z7744,(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1833,Z5230,Z1833,Z1833⟩,⟨(R u45 Z2385 45),(R (R Z5831 u103 103) u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z282,Z3632,Z7130,Z282⟩,⟨(R u93 Z1286 93),Z4594,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,Z5475,Z1969,Z1969⟩,⟨(R u113 Z2555 113),Z6086,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z504,Z3833,Z7362,Z504⟩,⟨(R u84 Z1444 84),Z4917,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2161,(R (R Z5595 u60 60) u124 124),Z2161,Z2161⟩,⟨Z2780,(R (R Z6334 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4155,(R (R Z7480 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z5097,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2266 u60 60),(R Z5724 u127 127),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z2998 u124 124),Z6723,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,(R (R Z6942 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1091,(R (R Z4458 u60 60) u124 124),Z7782,Z1091⟩,⟨Z1854,Z5266,Z1854,Z1854⟩,⟨(R Z2457 u16 16),(R (R Z5854 u60 60) u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z320,Z3675,Z7158,Z320⟩,⟨Z1328,(R Z4630 u103 103),Z1328,Z1328⟩,⟨Z2001,Z5499,Z2001,Z2001⟩,⟨(R u113 Z2603 113),Z6172,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z539,Z3875,(R (R Z7412 u16 16) u80 80),Z539⟩,⟨(R u29 Z1477 29),(R (R Z4963 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2182,(R (R Z5631 u103 103) u127 127),Z2182,Z2182⟩,⟨(R (R Z2834 u103 103) u127 127),Z6432,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4182,Z7520,(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5135 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2297 45),(R Z5746 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6783 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3531,Z7059,(R u65 Z127 65)⟩,⟨(R u88 Z1135 88),(R Z4524 u103 103),Z7834,(R u88 Z1135 88)⟩,⟨Z1870,(R (R Z5300 u60 60) u124 124),Z1870,Z1870⟩,⟨(R u49 Z2505 49),Z5902,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3718,(R (R Z7199 u16 16) u80 80),(R (R u8 Z376 8) u24 24)⟩,⟨Z1362,(R (R Z4664 u60 60) u124 124),Z1362,Z1362⟩,⟨(R u8 Z2046 8),Z5533,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6244,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z563,Z4074,(R (R Z7440 u16 16) u80 80),Z563⟩,⟨(R u93 Z1496 93),(R (R Z5009 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2214,(R (R Z5660 u60 60) u124 124),Z2214,Z2214⟩,⟨Z2867,Z6548,Z2867,Z2867⟩⟩,⟨⟨Z776,Z4220,Z7605,Z776⟩,⟨Z1755,(R (R Z5162 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u109 Z2320 109),(R Z5785 u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,Z6839,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,Z6864,(R u65 Z26 65)⟩,⟨(R Z959 u20 20),Z4336,Z7709,(R Z959 u20 20)⟩,⟨Z1821,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1821,Z1821⟩,⟨(R u109 Z2357 109),(R (R Z5814 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3589,Z7086,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4563,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1950,(R (R Z5451 u60 60) u124 124),Z1950,Z1950⟩,⟨(R u49 Z2526 49),Z6033,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z486,Z3767,(R (R Z7305 u16 16) u80 80),Z486⟩,⟨Z1412,(R Z4718 u127 127),Z1412,Z1412⟩,⟨Z2133,Z5573,Z2133,Z2133⟩,⟨Z2755,(R (R Z6312 u16 16) u80 80),Z2755,Z2755⟩⟩,⟨⟨Z600,Z4131,(R (R Z7464 u16 16) u80 80),Z600⟩,⟨(R u93 Z1533 93),(R Z5053 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2240,(R (R Z5702 u60 60) u124 124),Z2240,Z2240⟩,⟨Z2964,Z6648,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,Z6923,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4402,Z7750,(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1837,(R Z5234 u127 127),Z1837,Z1837⟩,⟨(R u45 Z2395 45),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z293,Z3642,Z7137,Z293⟩,⟨Z1304,Z4600,Z1304,Z1304⟩,⟨Z1974,Z5479,Z1974,Z1974⟩,⟨Z2575,(R (R Z6110 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z509,Z3845,Z7395,Z509⟩,⟨Z1451,Z4926,Z1451,Z1451⟩,⟨Z2166,(R (R Z5605 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2784,(R (R Z6341 u16 16) u80 80),Z2784,Z2784⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4160 u103 103),(R (R Z7486 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5107 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2270,(R Z5728 u103 103),Z2270,Z2270⟩,⟨Z3018,(R (R Z6733 u16 16) u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3491,Z7004,(R u1 Z99 1)⟩,⟨Z1113,Z4470,Z7797,Z1113⟩,⟨Z1858,Z5281,Z1858,Z1858⟩,⟨(R Z2483 u80 80),(R (R (R Z5861 u60 60) u124 124) u127 127),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z347 u72 72),Z3682,Z7168,(R Z347 u72 72)⟩,⟨Z1345,(R (R (R Z4638 u60 60) u103 103) u124 124),Z1345,Z1345⟩,⟨Z2031,(R (R Z5503 u60 60) u124 124),Z2031,Z2031⟩,⟨(R u113 Z2613 113),Z6184,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z544,Z3881,(R (R Z7416 u16 16) u80 80),Z544⟩,⟨(R u93 Z1484 93),(R Z4971 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2186,(R Z5642 u127 127),Z2186,Z2186⟩,⟨(R (R Z2838 u103 103) u127 127),Z6496,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z724,(R Z4187 u127 127),Z7527,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5142,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2301 45),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6787 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z139,Z3538,Z7066,Z139⟩,⟨Z1160,Z4538,Z1160,Z1160⟩,⟨(R u45 Z1880 45),Z5305,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2509 113),Z5968,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z406,Z3724,Z7209,Z406⟩,⟨Z1370,(R (R Z4682 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2067,Z5537,Z2067,Z2067⟩,⟨(R u84 Z2670 84),Z6264,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z568,Z4086,(R (R Z7445 u16 16) u80 80),Z568⟩,⟨Z1500,Z5017,Z1500,Z1500⟩,⟨Z2220,Z5675,Z2220,Z2220⟩,⟨(R u88 Z2873 88),Z6564,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4227,Z7610,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,(R Z5167 u103 103),Z1761,Z1761⟩,⟨(R u109 Z2324 109),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3272 64),Z6843,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3280 64),Z6851,(R u1 Z9 1)⟩,⟨Z901,(R (R Z4243 u60 60) u124 124),Z7689,Z901⟩,⟨Z1788,(R (R Z5175 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u45 Z2330 45),Z5800,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3564,(R (R Z7073 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R Z1172 u24 24),(R (R Z4544 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1928,(R (R Z5310 u60 60) u124 124),Z1928,Z1928⟩,⟨(R u113 Z2514 113),Z5992,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3737,(R (R Z7293 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1389,(R (R Z4698 u60 60) u124 124),Z1389,Z1389⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5556 u60 60) u124 124),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2713 113),Z6288,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z579,Z4106,(R (R Z7451 u16 16) u80 80),Z579⟩,⟨(R u29 Z1505 29),Z5025,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2229,(R Z5685 u103 103),Z2229,Z2229⟩,⟨(R Z2887 u128 128),Z6588,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,Z6871,(R u65 Z31 65)⟩,⟨Z980,(R (R Z4358 u60 60) u124 124),Z7734,Z980⟩,⟨Z1826,Z5218,Z1826,Z1826⟩,⟨(R u109 Z2362 109),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z247,Z3613,Z7103,Z247⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z4580 u60 60) u124 124),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1960,Z5459,Z1960,Z1960⟩,⟨(R u49 Z2532 49),(R (R Z6044 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z496,Z3797,Z7314,Z496⟩,⟨Z1425,(R (R (R Z4727 u60 60) u124 124) u127 127),Z1425,Z1425⟩,⟨Z2151,Z5579,Z2151,Z2151⟩,⟨Z2768,(R (R Z6321 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R Z612 u80 80),Z4143,(R (R Z7470 u16 16) u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1554 29),Z5064,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2246,(R (R Z5714 u60 60) u124 124),Z2246,Z2246⟩,⟨Z2990,Z6680,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,(R (R Z6935 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z1039 84),Z4426,Z7771,(R u84 Z1039 84)⟩,⟨Z1847,(R (R Z5255 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u109 Z2412 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z298,Z3651,Z7147,Z298⟩,⟨Z1316,Z4615,Z1316,Z1316⟩,⟨Z1987,(R (R Z5487 u103 103) u127 127),Z1987,Z1987⟩,⟨(R u49 Z2586 49),Z6144,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z519,Z3854,(R (R Z7403 u16 16) u80 80),Z519⟩,⟨(R u29 Z1469 29),(R (R Z4934 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2174,Z5620,Z2174,Z2174⟩,⟨Z2796,Z6392,Z2796,Z2796⟩⟩,⟨⟨(R Z693 u16 16),Z4168,Z7512,(R Z693 u16 16)⟩,⟨(R Z1604 u127 127),(R Z5114 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2279,Z5736,Z2279,Z2279⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6764 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,Z7023,(R u1 Z104 1)⟩,⟨(R Z1119 u24 24),(R Z4511 u127 127),Z7806,(R Z1119 u24 24)⟩,⟨Z1863,(R Z5288 u103 103),Z1863,Z1863⟩,⟨(R u49 Z2490 49),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3707,(R (R Z7192 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1354,(R (R Z4646 u103 103) u127 127),Z1354,Z1354⟩,⟨(R u8 Z2037 8),Z5515,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2626,Z6212,Z2626,Z2626⟩⟩,⟨⟨Z551,Z4050,(R (R Z7421 u16 16) u80 80),Z551⟩,⟨(R u93 Z1489 93),(R (R Z4988 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2199,Z5648,Z2199,Z2199⟩,⟨Z2843,Z6516,Z2843,Z2843⟩⟩,⟨⟨(R Z748 u16 16),Z4207,Z7550,(R Z748 u16 16)⟩,⟨Z1729,Z5152,Z1729,Z1729⟩,⟨(R u109 Z2313 109),(R Z5764 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3202,Z6801,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,Z6856,(R u65 Z19 65)⟩,⟨(R u84 Z922 84),(R Z4250 u127 127),Z7698,(R u84 Z922 84)⟩,⟨(R Z1813 u103 103),(R (R Z5184 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u45 Z2334 45),Z5807,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3570,(R (R Z7077 u16 16) u80 80),(R u84 Z181 84)⟩,⟨(R u88 Z1181 88),(R Z4550 u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1940,(R (R Z5428 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u113 Z2518 113),Z6008,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z459,Z3756,(R (R Z7298 u16 16) u80 80),Z459⟩,⟨Z1396,Z4703,Z1396,Z1396⟩,⟨(R u45 Z2089 45),(R Z5561 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2744,(R (R Z6300 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R Z587 u16 16),Z4114,(R (R Z7456 u16 16) u80 80),(R Z587 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5034 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2233,Z5694,Z2233,Z2233⟩,⟨(R u113 Z2927 113),Z6616,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,Z6881,(R u1 Z36 1)⟩,⟨(R u84 Z1018 84),(R Z4366 u127 127),Z7741,(R u84 Z1018 84)⟩,⟨Z1830,Z5225,Z1830,Z1830⟩,⟨Z2382,(R (R Z5827 u103 103) u127 127),Z2382,Z2382⟩⟩,⟨⟨(R u8 Z263 8),Z3617,Z7126,(R u8 Z263 8)⟩,⟨(R u29 Z1261 29),(R Z4588 u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1966,Z5468,Z1966,Z1966⟩,⟨(R u113 Z2552 113),Z6068,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z501,Z3818,Z7345,Z501⟩,⟨Z1440,(R Z4732 u127 127),Z1440,Z1440⟩,⟨Z2158,(R (R (R Z5585 u60 60) u124 124) u127 127),Z2158,Z2158⟩,⟨Z2774,(R (R Z6328 u16 16) u80 80),Z2774,Z2774⟩⟩,⟨⟨(R Z616 u80 80),Z4151,(R (R Z7476 u16 16) u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2255,Z5720,Z2255,Z2255⟩,⟨(R Z2995 u124 124),(R (R Z6716 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R (R Z6939 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),(R Z4439 u103 103),Z7776,(R u93 Z1070 93)⟩,⟨Z1851,Z5262,Z1851,Z1851⟩,⟨(R u64 Z2447 64),(R (R Z5850 u60 60) u124 124),(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨(R u8 Z308 8),Z3671,Z7153,(R u8 Z308 8)⟩,⟨Z1323,(R Z4624 u103 103),Z1323,Z1323⟩,⟨Z1998,(R Z5493 u127 127),Z1998,Z1998⟩,⟨(R u49 Z2590 49),Z6155,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z535,Z3866,(R (R Z7407 u16 16) u80 80),Z535⟩,⟨(R u29 Z1473 29),(R Z4958 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2178,(R Z5627 u103 103),Z2178,Z2178⟩,⟨Z2805,Z6420,Z2805,Z2805⟩⟩,⟨⟨Z714,(R (R Z4178 u60 60) u124 124),Z7517,Z714⟩,⟨(R u88 Z1643 88),(R (R Z5124 u60 60) u124 124),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2290,Z5743,Z2290,Z2290⟩,⟨(R (R Z3050 u124 124) u127 127),Z6774,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3527,(R (R Z7053 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1131,Z4520,Z7818,Z1131⟩,⟨Z1867,Z5294,Z1867,Z1867⟩,⟨(R u49 Z2497 49),(R Z5871 u127 127),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3713,(R (R Z7196 u16 16) u80 80),(R u8 Z366 8)⟩,⟨Z1358,Z4659,Z1358,Z1358⟩,⟨(R u8 Z2043 8),Z5526,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2651 u20 20),Z6228,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z560,Z4062,(R (R Z7437 u16 16) u80 80),Z560⟩,⟨(R u93 Z1493 93),(R Z5004 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2211,(R Z5655 u103 103),Z2211,Z2211⟩,⟨(R u64 Z2851 64),Z6536,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4216,Z7580,(R Z772 u80 80)⟩,⟨Z1749,Z5159,Z1749,Z1749⟩,⟨(R u109 Z2317 109),(R Z5778 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3208 u128 128),Z6830,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,Z6860,(R u65 Z23 65)⟩,⟨Z936,Z4318,Z7706,Z936⟩,⟨Z1818,Z5188,Z1818,Z1818⟩,⟨(R u45 Z2338 45),(R (R Z5811 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3581,Z7082,(R Z189 u72 72)⟩,⟨(R u88 Z1229 88),Z4556,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1947,(R (R Z5440 u60 60) u124 124),Z1947,Z1947⟩,⟨(R u49 Z2523 49),Z6024,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z475,Z3762,(R (R Z7302 u16 16) u80 80),Z475⟩,⟨Z1409,(R (R Z4711 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u109 Z2116 109),(R (R Z5565 u103 103) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2752,(R (R Z6309 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z593,Z4123,(R (R Z7461 u16 16) u80 80),Z593⟩,⟨(R u93 Z1530 93),(R (R Z5048 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2237,Z5698,Z2237,Z2237⟩,⟨Z2946,Z6636,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,Z6907,(R u1 Z41 1)⟩,⟨(R u84 Z1024 84),Z4387,Z7745,(R u84 Z1024 84)⟩,⟨Z1834,Z5231,Z1834,Z1834⟩,⟨(R u45 Z2386 45),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z283,Z3633,Z7131,Z283⟩,⟨(R u93 Z1287 93),Z4595,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1971,Z5476,Z1971,Z1971⟩,⟨(R u113 Z2556 113),Z6092,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z506,Z3837,Z7372,Z506⟩,⟨Z1445,(R (R Z4918 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2162,Z5601,Z2162,Z2162⟩,⟨Z2781,(R (R Z6337 u16 16) u80 80),Z2781,Z2781⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4156,(R (R Z7481 u16 16) u80 80),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1568 29),Z5098,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2267 u60 60),(R Z5725 u103 103),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z2999,Z6724,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,(R (R Z6943 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1095,(R (R Z4459 u60 60) u124 124),Z7784,Z1095⟩,⟨Z1855,(R Z5267 u127 127),Z1855,Z1855⟩,⟨Z2466,(R (R Z5857 u60 60) u124 124),Z2466,Z2466⟩⟩,⟨⟨Z326,Z3677,Z7159,Z326⟩,⟨Z1330,(R Z4631 u103 103),Z1330,Z1330⟩,⟨Z2002,(R (R Z5500 u60 60) u124 124),Z2002,Z2002⟩,⟨(R u113 Z2604 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z541,Z3876,(R (R Z7413 u16 16) u80 80),Z541⟩,⟨(R u29 Z1480 29),(R Z4965 u127 127),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2183,Z5633,Z2183,Z2183⟩,⟨(R Z2835 u127 127),Z6436,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4183,Z7522,(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5139,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2298 45),(R (R Z5747 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6784 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3533,Z7060,(R u65 Z128 65)⟩,⟨(R u88 Z1137 88),Z4527,Z7840,(R u88 Z1137 88)⟩,⟨Z1871,(R Z5302 u127 127),Z1871,Z1871⟩,⟨(R u113 Z2506 113),Z5956,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3719,(R (R Z7200 u16 16) u80 80),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1365,Z4667,Z1365,Z1365⟩,⟨(R u8 Z2049 8),(R Z5534 u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2660,Z6252,Z2660,Z2660⟩⟩,⟨⟨Z564,Z4075,(R (R Z7441 u16 16) u80 80),Z564⟩,⟨(R u93 Z1497 93),Z5010,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2215,Z5667,Z2215,Z2215⟩,⟨Z2869,Z6552,Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4222 u103 103),Z7607,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,Z5163,Z1756,Z1756⟩,⟨(R u109 Z2321 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3266 64),Z6840,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,Z6865,(R u65 Z27 65)⟩,⟨(R Z960 u20 20),(R Z4338 u103 103),Z7710,(R Z960 u20 20)⟩,⟨Z1822,(R Z5192 u127 127),Z1822,Z1822⟩,⟨(R u109 Z2358 109),(R (R (R Z5815 u60 60) u124 124) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3591,Z7088,(R u65 Z227 65)⟩,⟨(R u88 Z1236 88),Z4574,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1951,Z5452,Z1951,Z1951⟩,⟨(R u49 Z2528 49),Z6035,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z488,Z3773,Z7307,Z488⟩,⟨Z1413,(R (R Z4722 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2136,(R (R Z5574 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2757,(R (R Z6313 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z601,Z4132,(R (R Z7465 u16 16) u80 80),Z601⟩,⟨(R u93 Z1534 93),(R (R Z5054 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2241,Z5703,Z2241,Z2241⟩,⟨Z2965,Z6656,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3439,Z6925,(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4410 u60 60) u124 124),Z7754,(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1838,Z5242,Z1838,Z1838⟩,⟨(R u45 Z2396 45),(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3644,Z7138,(R Z294 u72 72)⟩,⟨Z1307,Z4603,Z1307,Z1307⟩,⟨Z1975,(R Z5480 u127 127),Z1975,Z1975⟩,⟨(R u49 Z2576 49),(R (R Z6111 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z510,Z3847,(R (R Z7398 u16 16) u80 80),Z510⟩,⟨(R u84 Z1453 84),Z4928,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2170,(R Z5607 u127 127),Z2170,Z2170⟩,⟨Z2785,(R (R Z6342 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4162,Z7490,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z5108,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2272,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2272,Z2272⟩,⟨(R Z3021 u60 60),Z6743,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,Z7007,(R u1 Z100 1)⟩,⟨Z1114,Z4475,Z7798,Z1114⟩,⟨Z1859,(R (R Z5282 u60 60) u124 124),Z1859,Z1859⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z5863 u60 60) u124 124),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3684,(R (R Z7173 u16 16) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1347,(R (R (R Z4639 u60 60) u103 103) u124 124),Z1347,Z1347⟩,⟨Z2032,(R Z5505 u127 127),Z2032,Z2032⟩,⟨(R u113 Z2614 113),Z6192,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z545,Z3883,(R (R Z7417 u16 16) u80 80),Z545⟩,⟨(R u93 Z1485 93),Z4975,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2188,Z5643,Z2188,Z2188⟩,⟨(R (R Z2839 u103 103) u127 127),Z6500,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z741,(R Z4188 u127 127),Z7528,Z741⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5143,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2302 45),(R Z5752 u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6788 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3540,(R (R Z7068 u16 16) u80 80),Z141⟩,⟨Z1165,Z4539,Z1165,Z1165⟩,⟨(R u109 Z1906 109),(R Z5306 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2510 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3725,Z7213,(R u1 Z408 1)⟩,⟨Z1375,(R (R Z4683 u60 60) u124 124),Z1375,Z1375⟩,⟨Z2068,(R (R Z5539 u60 60) u124 124),Z2068,Z2068⟩,⟨(R u84 Z2673 84),Z6272,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z569,Z4087,(R (R Z7446 u16 16) u80 80),Z569⟩,⟨(R u29 Z1501 29),(R (R Z5018 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2222,(R (R Z5677 u60 60) u124 124),Z2222,Z2222⟩,⟨(R u88 Z2876 88),Z6572,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4231,Z7613,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1762,Z1762⟩,⟨(R u109 Z2325 109),(R Z5794 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3273 64),Z6845,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u64 Z3284 64),Z6852,(R u1 Z10 1)⟩,⟨(R Z906 u20 20),Z4246,Z7690,(R Z906 u20 20)⟩,⟨Z1789,Z5179,Z1789,Z1789⟩,⟨(R u45 Z2331 45),Z5803,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3566,(R (R Z7074 u16 16) u80 80),(R u84 Z175 84)⟩,⟨(R u88 Z1175 88),Z4546,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1931,(R (R (R Z5311 u60 60) u124 124) u127 127),Z1931,Z1931⟩,⟨(R u113 Z2515 113),Z5996,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3738,(R (R Z7294 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z4699 u60 60) u124 124),Z1392,Z1392⟩,⟨(R (R Z2080 u72 72) u103 103),Z5557,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2714 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z580,(R (R Z4110 u60 60) u124 124),(R (R Z7453 u16 16) u80 80),Z580⟩,⟨(R u29 Z1506 29),(R (R Z5026 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2230,(R (R Z5686 u103 103) u127 127),Z2230,Z2230⟩,⟨(R u49 Z2895 49),Z6592,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,Z6872,(R u65 Z32 65)⟩,⟨Z988,(R (R Z4359 u60 60) u124 124),Z7735,Z988⟩,⟨Z1827,(R (R Z5219 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u109 Z2363 109),(R Z5821 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u8 Z259 8),Z3614,Z7105,(R u8 Z259 8)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4582,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1961,(R (R Z5461 u60 60) u124 124),Z1961,Z1961⟩,⟨(R u113 Z2549 113),Z6052,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z497,Z3799,Z7318,Z497⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R (R Z4728 u60 60) u124 124) u127 127),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2152,(R Z5580 u127 127),Z2152,Z2152⟩,⟨Z2769,(R (R Z6322 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R Z613 u80 80),Z4146,(R (R Z7471 u16 16) u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1555 29),Z5067,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2249,(R Z5717 u103 103),Z2249,Z2249⟩,⟨Z2991,Z6692,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R (R Z6936 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1042,Z4427,Z7772,Z1042⟩,⟨Z1848,Z5256,Z1848,Z1848⟩,⟨(R u109 Z2421 109),(R (R Z5847 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3652,Z7148,(R Z299 u72 72)⟩,⟨Z1318,Z4616,Z1318,Z1318⟩,⟨Z1989,Z5489,Z1989,Z1989⟩,⟨(R u49 Z2587 49),Z6148,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z522,Z3855,(R (R Z7404 u16 16) u80 80),Z522⟩,⟨(R u29 Z1470 29),(R Z4936 u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2175,(R (R Z5622 u60 60) u124 124),Z2175,Z2175⟩,⟨Z2797,Z6408,Z2797,Z2797⟩⟩,⟨⟨(R Z694 u16 16),Z4170,Z7513,(R Z694 u16 16)⟩,⟨Z1606,Z5116,Z1606,Z1606⟩,⟨Z2281,(R Z5737 u127 127),Z2281,Z2281⟩,⟨(R (R Z3047 u124 124) u127 127),Z6766,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,Z7027,(R u65 Z115 65)⟩,⟨(R Z1121 u24 24),Z4516,Z7808,(R Z1121 u24 24)⟩,⟨Z1864,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1864,Z1864⟩,⟨(R u49 Z2492 49),(R Z5868 u127 127),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3708,(R (R Z7193 u16 16) u80 80),(R u8 Z354 8)⟩,⟨Z1355,(R (R Z4647 u103 103) u127 127),Z1355,Z1355⟩,⟨Z2038,Z5516,Z2038,Z2038⟩,⟨Z2628,Z6216,Z2628,Z2628⟩⟩,⟨⟨Z556,Z4051,(R (R Z7434 u16 16) u80 80),Z556⟩,⟨(R u93 Z1490 93),Z4992,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2205,(R (R Z5650 u60 60) u124 124),Z2205,Z2205⟩,⟨(R u64 Z2845 64),Z6520,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z750,Z4210,Z7552,Z750⟩,⟨Z1730,(R (R Z5154 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u109 Z2314 109),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3205 u128 128),Z6809,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,Z6857,(R u65 Z20 65)⟩,⟨(R u84 Z923 84),(R Z4251 u127 127),Z7699,(R u84 Z923 84)⟩,⟨(R Z1814 u103 103),Z5185,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2335 45),(R (R Z5808 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z182,Z3572,(R (R Z7078 u16 16) u80 80),Z182⟩,⟨(R u88 Z1184 88),(R Z4551 u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1943,Z5437,Z1943,Z1943⟩,⟨(R u113 Z2519 113),Z6012,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z466,Z3758,(R (R Z7299 u16 16) u80 80),Z466⟩,⟨Z1406,(R Z4706 u127 127),Z1406,Z1406⟩,⟨(R u45 Z2095 45),(R Z5562 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2748,(R (R Z6305 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R Z588 u16 16),Z4115,(R (R Z7457 u16 16) u80 80),(R Z588 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5035 u103 103) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2234,(R (R Z5695 u60 60) u124 124),Z2234,Z2234⟩,⟨(R u113 Z2928 113),Z6620,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3397,(R (R Z6886 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4370,Z7742,(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1831,(R Z5227 u103 103),Z1831,Z1831⟩,⟨(R u45 Z2383 45),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z267,Z3619,Z7128,Z267⟩,⟨(R u29 Z1267 29),(R Z4591 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1967,(R (R Z5470 u60 60) u124 124),Z1967,Z1967⟩,⟨(R u113 Z2553 113),Z6080,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z502,Z3823,Z7351,Z502⟩,⟨(R u84 Z1441 84),Z4906,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2159,Z5592,Z2159,Z2159⟩,⟨Z2775,(R (R Z6330 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨(R Z617 u80 80),Z4152,(R (R Z7477 u16 16) u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1565 29),Z5093,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2257,(R (R Z5722 u60 60) u124 124),Z2257,Z2257⟩,⟨(R Z2996 u124 124),Z6721,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R (R Z6940 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),Z4451,Z7777,(R u93 Z1076 93)⟩,⟨Z1852,Z5263,Z1852,Z1852⟩,⟨(R u64 Z2449 64),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u8 Z309 8),Z3672,Z7154,(R u8 Z309 8)⟩,⟨Z1325,(R Z4627 u103 103),Z1325,Z1325⟩,⟨Z1999,(R (R Z5496 u60 60) u124 124),Z1999,Z1999⟩,⟨(R u49 Z2591 49),Z6156,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z536,Z3868,(R (R Z7408 u16 16) u80 80),Z536⟩,⟨(R u29 Z1474 29),Z4960,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2179,(R Z5628 u103 103),Z2179,Z2179⟩,⟨Z2807,Z6424,Z2807,Z2807⟩⟩,⟨⟨Z715,(R (R Z4179 u60 60) u124 124),Z7518,Z715⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5126 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2291 u124 124),(R (R Z5744 u60 60) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3051 u127 127),(R (R Z6779 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3528,Z7055,(R u65 Z125 65)⟩,⟨(R u88 Z1133 88),(R Z4522 u103 103),Z7821,(R u88 Z1133 88)⟩,⟨Z1868,(R (R Z5295 u60 60) u124 124),Z1868,Z1868⟩,⟨(R u49 Z2500 49),(R (R (R Z5872 u60 60) u124 124) u127 127),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3715,(R (R Z7197 u16 16) u80 80),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1359,(R (R Z4662 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2044,Z5527,Z2044,Z2044⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6234 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z561,Z4070,(R (R Z7438 u16 16) u80 80),Z561⟩,⟨(R u93 Z1494 93),Z5005,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2212,Z5657,Z2212,Z2212⟩,⟨Z2852,Z6540,Z2852,Z2852⟩⟩,⟨⟨(R Z773 u80 80),Z4218,Z7589,(R Z773 u80 80)⟩,⟨Z1751,Z5160,Z1751,Z1751⟩,⟨(R u109 Z2318 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z6831,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,Z6861,(R u65 Z24 65)⟩,⟨(R Z957 u20 20),Z4331,Z7707,(R Z957 u20 20)⟩,⟨Z1819,(R Z5189 u127 127),Z1819,Z1819⟩,⟨(R u45 Z2339 45),Z5812,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z194,Z3582,Z7084,Z194⟩,⟨(R u88 Z1231 88),(R Z4559 u103 103),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1948,(R Z5442 u127 127),Z1948,Z1948⟩,⟨(R u49 Z2524 49),Z6030,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z478,Z3763,(R (R Z7303 u16 16) u80 80),Z478⟩,⟨Z1410,(R (R Z4712 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u109 Z2121 109),Z5568,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2753,(R (R Z6310 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z594,Z4124,(R (R Z7462 u16 16) u80 80),Z594⟩,⟨(R u93 Z1531 93),(R (R Z5051 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2238,(R (R Z5699 u60 60) u124 124),Z2238,Z2238⟩,⟨Z2953,Z6640,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3422,(R (R Z6917 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z4392 u103 103),Z7746,(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1835,(R (R Z5232 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u45 Z2393 45),(R Z5833 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z290,Z3639,Z7132,Z290⟩,⟨(R u93 Z1292 93),Z4596,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,Z5477,Z1972,Z1972⟩,⟨(R u113 Z2557 113),Z6096,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z507,Z3841,Z7378,Z507⟩,⟨(R u84 Z1447 84),Z4922,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2164,Z5603,Z2164,Z2164⟩,⟨Z2782,(R (R Z6338 u16 16) u80 80),Z2782,Z2782⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4158 u103 103),(R (R Z7483 u16 16) u80 80),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1569 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2268 u60 60),(R Z5726 u103 103),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3011,Z6725,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R (R Z6944 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1101,Z4462,Z7785,Z1101⟩,⟨Z1856,(R (R Z5274 u60 60) u124 124),Z1856,Z1856⟩,⟨Z2472,(R Z5859 u127 127),Z2472,Z2472⟩⟩,⟨⟨Z340,Z3679,Z7163,Z340⟩,⟨Z1336,(R Z4635 u103 103),Z1336,Z1336⟩,⟨Z2003,Z5501,Z2003,Z2003⟩,⟨(R u113 Z2605 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z542,Z3877,(R (R Z7414 u16 16) u80 80),Z542⟩,⟨(R u29 Z1481 29),Z4968,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2184,Z5636,Z2184,Z2184⟩,⟨(R Z2836 u103 103),Z6440,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z721 u80 80),Z4184,Z7524,(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5140 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2299 45),(R Z5749 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6785 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3534,Z7061,(R u65 Z129 65)⟩,⟨Z1146,Z4534,Z1146,Z1146⟩,⟨(R u45 Z1873 45),Z5303,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2507 113),Z5960,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3721,Z7204,(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1368,(R Z4671 u127 127),Z1368,Z1368⟩,⟨(R u8 Z2050 8),Z5535,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u84 Z2664 84),Z6256,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z565,Z4078,(R (R Z7442 u16 16) u80 80),Z565⟩,⟨(R u93 Z1498 93),(R Z5011 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2217,(R (R Z5669 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u88 Z2870 88),Z6556,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4223 u103 103),Z7608,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1759,(R Z5164 u127 127),Z1759,Z1759⟩,⟨(R u109 Z2322 109),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3267 64),Z6841,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,Z6867,(R u65 Z28 65)⟩,⟨Z962,(R Z4340 u103 103),Z7712,Z962⟩,⟨Z1823,Z5211,Z1823,Z1823⟩,⟨(R u109 Z2359 109),(R Z5816 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3594,Z7091,(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4576,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1953,(R Z5456 u103 103),Z1953,Z1953⟩,⟨(R u49 Z2529 49),Z6036,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z489,Z3774,Z7309,Z489⟩,⟨Z1414,(R (R Z4723 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2138,(R Z5576 u127 127),Z2138,Z2138⟩,⟨Z2759,(R (R Z6314 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z606,Z4134,(R (R Z7466 u16 16) u80 80),Z606⟩,⟨(R u93 Z1535 93),(R (R (R Z5055 u60 60) u124 124) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2242,(R (R Z5705 u60 60) u124 124),Z2242,Z2242⟩,⟨(R Z2968 u60 60),Z6664,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,Z6930,(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4415,Z7764,(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1840,(R (R Z5244 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u45 Z2397 45),(R (R Z5837 u103 103) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3645,Z7139,(R Z295 u72 72)⟩,⟨Z1309,Z4607,Z1309,Z1309⟩,⟨Z1976,(R Z5483 u103 103),Z1976,Z1976⟩,⟨(R u49 Z2577 49),Z6120,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z511,Z3848,(R (R Z7400 u16 16) u80 80),Z511⟩,⟨(R u84 Z1456 84),(R Z4929 u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2171,Z5612,Z2171,Z2171⟩,⟨Z2786,(R (R Z6343 u16 16) u80 80),Z2786,Z2786⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4163,Z7491,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5110,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2273,(R Z5730 u103 103),Z2273,Z2273⟩,⟨(R Z3023 u60 60),Z6744,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,Z7017,(R u1 Z101 1)⟩,⟨(R Z1116 u24 24),Z4487,Z7799,(R Z1116 u24 24)⟩,⟨Z1860,Z5283,Z1860,Z1860⟩,⟨(R (R Z2485 u80 80) u128 128),Z5864,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3686,(R (R Z7188 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1349,(R (R (R Z4640 u60 60) u103 103) u124 124),Z1349,Z1349⟩,⟨Z2033,(R (R Z5506 u60 60) u124 124),Z2033,Z2033⟩,⟨(R u113 Z2615 113),Z6200,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z546,Z3884,(R (R Z7418 u16 16) u80 80),Z546⟩,⟨(R u93 Z1486 93),(R (R Z4976 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2189,(R (R Z5644 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2840,Z6504,Z2840,Z2840⟩⟩,⟨⟨(R Z745 u16 16),Z4198,Z7529,(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5145 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2303 45),(R (R Z5758 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3158,(R (R Z6789 u16 16) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3542,(R (R Z7069 u16 16) u80 80),(R u8 Z146 8)⟩,⟨Z1167,(R (R Z4541 u60 60) u124 124),Z1167,Z1167⟩,⟨(R Z1920 u103 103),(R (R Z5307 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2511 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z429,Z3729,Z7267,Z429⟩,⟨Z1377,(R (R Z4684 u60 60) u124 124),Z1377,Z1377⟩,⟨Z2070,Z5540,Z2070,Z2070⟩,⟨(R Z2675 u124 124),Z6276,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z573,Z4088,(R (R Z7447 u16 16) u80 80),Z573⟩,⟨(R u29 Z1502 29),(R Z5021 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2223,Z5678,Z2223,Z2223⟩,⟨(R u88 Z2879 88),Z6576,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4234,Z7618,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1763,(R Z5170 u103 103),Z1763,Z1763⟩,⟨(R u109 Z2326 109),(R (R Z5795 u103 103) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3274 64),Z6848,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35078 ok35078)
