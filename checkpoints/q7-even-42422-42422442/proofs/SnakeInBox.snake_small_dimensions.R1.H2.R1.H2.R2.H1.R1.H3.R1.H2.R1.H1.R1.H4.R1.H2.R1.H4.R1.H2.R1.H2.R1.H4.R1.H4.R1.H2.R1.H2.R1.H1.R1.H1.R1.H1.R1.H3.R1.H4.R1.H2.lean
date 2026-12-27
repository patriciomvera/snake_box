import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s33390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 1044942878038065208) (lf 57349)) (node (lf 10330573028832560988168) (lf 6198808649475800924176) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542185) (lf 8265060171711282511912) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106603545) (lf 1107976778201088038) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 22541666230281) (lf 3391835) (lf 22541666230281) (lf 22541666230281)) (node (lf 88255274378863047984037892) (lf 138548129792016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 109962840309806) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 1071975467697504264) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552966797) (lf 1135014318682636312) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452171) (lf 7084261378811794538524) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 12885540928) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 1099005862360285204) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190675) (lf 864791194952532022) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 95668115193886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 972862741059141644) (lf 16309199059) (lf 16309199059)) (node (lf 13798700558169410289718) (lf 15839313990) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1597579) (lf 3227943) (lf 129757942939716) (lf 1597579)) (node (lf 972878684850651272) (lf 7527028265980833103888) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288604825) (lf 8264925065921484406828) (lf 106115288604825) (lf 106115288604825)) (node (lf 119311441666201) (lf 130855172530246) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 92918464454789) (lf 3252619) (lf 92918464454789) (lf 92918464454789)) (node (lf 30239724216359) (lf 7895963151853741735960) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151800) (lf 819754093462863924) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942040) (lf 6051198666989325418510) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 81605370723245044590043142) (lf 89620801503262) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1062944631225090188) (lf 7822194192156302082076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 972888033719779464) (lf 116561655005256) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040960235) (lf 9002749780780306956310) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822122132367603810436) (lf 109962102161480) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 9298059819944828796958) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771155) (lf 10403086356) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153060609204125884) (lf 1949932) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 140753059381336) (lf 10000343173)) (node (lf 85837127663780156267462668) (lf 783705505234534416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 7527172396562072010796) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 9002677715489687502856) (lf 1810635) (lf 1810635))) (node (node (lf 1006739467) (lf 878294295977984016) (lf 1006739467) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 7084360455804573614104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 1008905279020580916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 1071946880797409294) (lf 1876131) (lf 1876131))) (node (node (lf 1140973577) (lf 783720904101576748) (lf 1140973577) (lf 1140973577)) (node (lf 1071952929991475342) (lf 9297978754052024352796) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 14362001486) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930401964) (lf 118758262374436) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 87421443301511) (lf 117653516173379) (lf 87421443301511) (lf 87421443301511)) (node (lf 34638441930791) (lf 9297933724652820332584) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 130852286808086) (lf 1761367) (lf 1761367)) (node (lf 141304224555201) (lf 1044936279626022948) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 2617368583) (lf 2617368583)) (node (lf 855771350710796430) (lf 105562780467216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 9298167914032467279916) (lf 12953559213) (lf 12953559213)) (node (lf 6241820701) (lf 1062939681140015112) (lf 6241820701) (lf 6241820701))) (node (node (lf 81000834017446539126980612) (lf 1134996725959720976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128105521160359) (lf 7822320290746845429784) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217785703672605851654) (lf 109963377180726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 15838904340) (lf 16443580645) (lf 16443580645))) (node (node (lf 82814444134824463330082835) (lf 900815593925050414) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362444817) (lf 8265096193911231774748) (lf 4362444817) (lf 4362444817)) (node (lf 5302231057) (lf 747682759421771784) (lf 5302231057) (lf 5302231057)) (node (lf 13724904574675183108148) (lf 15570763832) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7896026202252887867526) (lf 1135024762163740739) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968418967) (lf 7379517376979811090472) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 828752501791981604) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326217) (lf 1099005863434027044) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 1062968271663988792) (lf 77978150488493595035746308)) (node (lf 119307280507029) (lf 7379400270195359711248) (lf 119307280507029) (lf 119307280507029)) (node (lf 94298575369917379513745432) (lf 1008898681950814248) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 53332287332425) (lf 972878684984377400) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119098552453) (lf 7379400274593406222360) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581247) (lf 112161863598126) (lf 1581247) (lf 1581247)) (node (lf 6376054815) (lf 140753058725896) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980976582794) (lf 864776894858919964) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1417261) (lf 6420223628153316507676) (lf 1417261) (lf 1417261)) (node (lf 5973286921) (lf 9298113881832055013440) (lf 5973286921) (lf 5973286921)) (node (lf 16040911015) (lf 90170020102166) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136283283) (lf 1135007172595253302) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864357) (lf 98966650126366) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309182611) (lf 1107970729880502284) (lf 16309182611) (lf 16309182611)) (node (lf 135805995245751) (lf 17181491270) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1089541) (lf 3457325) (lf 140753461870660) (lf 1089541)) (node (lf 221195) (lf 9297915697060171284496) (lf 221195) (lf 221195)) (node (lf 833265998702641304) (lf 98967589650476) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622395033) (lf 130856380489816) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (node (lf 88859811120685952352403462) (lf 6715389545532692463640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441906360) (lf 864790089736650804) (lf 140750441906360) (lf 140750441906360)) (node (lf 140752589668568) (lf 107761669537806) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 96216999387271) (lf 1134996726899245086) (lf 96216999387271) (lf 96216999387271)) (node (lf 1433647) (lf 783712102304301084) (lf 1433647) (lf 1433647)) (node (lf 1044953874296242312) (lf 138551887888456) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943787) (lf 7969822184643240591382) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957885309060) (lf 112161125417036) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702591025301) (lf 116558836432926) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 882790749048438804) (lf 134704738771141) (lf 134704738771141)) (node (lf 17249001663) (lf 16376512628) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 15973843176) (lf 11074117765)) (node (lf 990878240020267148) (lf 7379508356586416799760) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1400987) (lf 109962706092076) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 91268592222216) (lf 1826971) (lf 1826971))) (node (node (lf 13624254603) (lf 878297594512916496) (lf 13624254603) (lf 13624254603)) (node (lf 22542605918217) (lf 98966247473176) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 8265105214304626065460) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 1044953870335934478) (lf 1892515) (lf 1892515))) (node (node (lf 1140957193) (lf 900814494413422636) (lf 1140957193) (lf 1140957193)) (node (lf 4362461229) (lf 105563585773596) (lf 4362461229) (lf 4362461229)) (node (lf 130305886822541) (lf 16912449614) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 135250937036836) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879239) (lf 1597518) (lf 118207768879239) (lf 118207768879239)) (node (lf 93694038668630720082395158) (lf 783718699374067752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 13154607172) (lf 48934106488855) (lf 48934106488855)) (node (lf 3219847) (lf 7305793448880598712356) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 4765048839) (lf 4765048839)) (node (lf 8191210140077751713934) (lf 7822320286348798918672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 98967723868206) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 1062940780651659272) (lf 15101305045) (lf 15101305045))) (node (node (lf 112709673787531) (lf 810737553325326360) (lf 112709673787531) (lf 112709673787531)) (node (lf 128104447385737) (lf 112160387203096) (lf 128104447385737) (lf 128104447385737)) (node (lf 127007083520135) (lf 9298113876334496874550) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676933) (lf 17181081620) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 11678277678) (lf 12013723795) (lf 12013723795)) (node (lf 532521) (lf 9298122869240100470812) (lf 532521) (lf 532521)) (node (lf 647185) (lf 130852286693384) (lf 647185) (lf 647185)) (node (lf 134706483601589) (lf 135252279214136) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 13745439023113) (lf 16912769148) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 100066832859176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 127554355945508) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 140753327390756) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 130857722904632) (lf 1335429)) (node (lf 101715094446217) (lf 7526983229984559317008) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974313) (lf 117659019165736) (lf 101717107974313) (lf 101717107974313)) (node (lf 103971162662587912732344344) (lf 972885282054144068) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 79791760605869320014209028) (lf 3490145) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 99517413499013) (lf 8264852997332330070040) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 11677581358) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 78074720927756) (lf 15101321375) (lf 15101321375))) (node (node (lf 25840603766799) (lf 954852741669879836) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739125925) (lf 7822176177757792567324) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906183) (lf 9298167925027583557696) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608430249) (lf 15570485270) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516071190661) (lf 954868679756505152) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 100066161770526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 10403037198) (lf 64327403610181) (lf 64327403610181)) (node (lf 1112522164304265398) (lf 134154915053656) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 129757942956102) (lf 4630585349)) (node (lf 1269899) (lf 7527046280379342618640) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 8264961094718503436332) (lf 516147) (lf 516147)) (node (lf 1008925627905540248) (lf 134156391768180) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 100616656707719) (lf 7895981166252251250712) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 7527172400960118521908) (lf 680003) (lf 680003)) (node (lf 827427) (lf 135249460641806) (lf 827427) (lf 827427))) (node (node (lf 711647915559436422) (lf 783718705078321192) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 25841409253391) (lf 7084360458003596869660) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 116561923440716) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 1153040261929697302) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447000599) (lf 954875284275494988) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 9298167906335885885470) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 10403102742) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753999085790) (lf 17181868148) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 1302559) (lf 7527091316375616405520) (lf 1302559) (lf 1302559)) (node (lf 8389140541) (lf 954857684640317484) (lf 8389140541) (lf 8389140541)) (node (lf 999920077649821850) (lf 118756383326216) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7453250302387237781643) (lf 918813493921341456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825541157) (lf 100065759117336) (lf 3825541157) (lf 3825541157)) (node (lf 7822338331541218279556) (lf 138550545711156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 6051207677487115059220) (lf 1990851) (lf 1990851))) (node (node (lf 79724123619464) (lf 954857689941966892) (lf 79724123619464) (lf 79724123619464)) (node (lf 3154452497) (lf 7822320292945868685340) (lf 3154452497) (lf 3154452497)) (node (lf 1062970472097464460) (lf 123159664394326) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662547) (lf 15570616358) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145171) (lf 14227767363) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957927) (lf 9297942731852075089960) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 1933467) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 1044943976207532068) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 417827) (lf 7822338300747308433424) (lf 417827) (lf 417827)) (node (lf 16980091037) (lf 100067235512366) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 1062950676256456712) (lf 14832804045) (lf 14832804045))) (node (node (lf 95117487743109) (lf 83568118489112) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044928033423917192) (lf 7896161310237346398232) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8486466154191170060422) (lf 900825483825446976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 1153012774004375572) (lf 15369543845) (lf 15369543845))) (node (node (lf 1220629) (lf 864790095440904244) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 7895963155152276619294) (lf 1466419) (lf 1466419)) (node (lf 630801) (lf 698139315498287116) (lf 630801) (lf 630801)) (node (lf 134705544077493) (lf 15570862148) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48929945346057) (lf 6198790635077291409424) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 105564391079976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 140748495478820) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3490067) (lf 1044943976341749798) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1153030369411907652) (lf 1335431)) (node (lf 828746454143238280) (lf 6420223621556246741008) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107875993) (lf 7084333445201925619756) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311441764553) (lf 1107993270875504708) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (node (lf 8412490009117514285188) (lf 6715371531134182948888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 123156980039726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 15570403340) (lf 1843297) (lf 1843297))) (node (node (lf 25840603750407) (lf 756694358199435294) (lf 25840603750407) (lf 25840603750407)) (node (lf 130303739076749) (lf 7084324429206577840156) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 112163608428616) (lf 119310502109321) (lf 119310502109321)) (node (lf 1049465172316979368) (lf 17181098006) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117108525670533) (lf 1135012667535679552) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973740181) (lf 9298023791147809767454) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 882790748645785614) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1711436586065559612) (lf 1949928) (lf 1711436586065559612) (lf 1711436586065559612)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 140753461887046) (lf 2483200005)) (node (lf 10478020865789331144716) (lf 9297933711458680799248) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548467) (lf 7822284272944942678060) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 78074452492296) (lf 778323) (lf 778323))) (node (node (lf 7379454317793297612932) (lf 3539325) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6715398561535624495238) (lf 7895990173451506008088) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 8265042163909842763828) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 7231862345302922264590) (lf 1892581) (lf 1892581))) (node (node (lf 783713206178758790) (lf 1008898686447255592) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015105872015) (lf 7084369465202851627036) (lf 105015105872015) (lf 105015105872015)) (node (lf 42336231399437) (lf 138552156323916) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 91270471270436) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84023517546404981246148614) (lf 13691805772) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 7379472340983537303592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 882790749182656534) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135255903944894) (lf 1062940782530707492) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 1543577607) (lf 1543577607)) (node (lf 10551960982613777399822) (lf 7527136352371890192400) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094009373) (lf 9298113870836938735660) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 134149546344456) (lf 8389402717) (lf 8389402717))) (node (node (lf 42333143965709) (lf 1008913528579162128) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716168335525) (lf 8265006119719660945432) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 105565330604086) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 107762072190996) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731948680) (lf 1135001675037114412) (lf 9731948680) (lf 9731948680)) (node (lf 385041) (lf 954848888547295260) (lf 385041) (lf 385041)) (node (lf 5302181903) (lf 698134917183275016) (lf 5302181903) (lf 5302181903)) (node (lf 1108019665060905138) (lf 17181229094) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118209782145159) (lf 1135023667417153620) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107859607) (lf 7822230227550390878248) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 16510050422) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211529) (lf 9002983975657512042532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3178841) (lf 11208417415) (lf 11208417415)) (node (lf 1466531) (lf 116557896908816) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 105564793733166) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 1044943974328483848) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552868493) (lf 10201096216) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154485291) (lf 117657945423896) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 8265060184905422045248) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 9002893894868871446548) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801155093) (lf 1008913530995081268) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308936883) (lf 7084324430306089467934) (lf 16308936883) (lf 16308936883)) (node (lf 794641) (lf 747682759690207244) (lf 794641) (lf 794641)) (node (lf 1103514964915290292) (lf 135253084520516) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48932092846101) (lf 7379382255796850196496) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772813337) (lf 8265042157312772997160) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 972868789379727398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 1099005863568244774) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 90117) (lf 3440925) (lf 1044943977549709368) (lf 90117)) (node (lf 10330573028832560971784) (lf 6346382602065745772560) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542169) (lf 112161460944936) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348809) (lf 140748629696550) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 40134926016521) (lf 3440987) (lf 40134926016521) (lf 40134926016521)) (node (lf 88255274414891845003001860) (lf 6346382606463792283672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575607) (lf 9298059828740921819182) (lf 12953575607) (lf 12953575607)) (node (lf 6510338127) (lf 1153040260990173192) (lf 6510338127) (lf 6510338127))) (node (node (lf 6346382602072256233604) (lf 734173611149213724) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15772016811) (lf 7379409283991684235292) (lf 15772016811) (lf 15772016811)) (node (lf 5973286981) (lf 1135012667535769664) (lf 5973286981) (lf 5973286981)) (node (lf 15638257831) (lf 140753058824212) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235091) (lf 100060793061411) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 7379508364282998194206) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 127553751842828) (lf 14295916691) (lf 14295916691)) (node (lf 1684411688424226870) (lf 15973531718) (lf 1684411688424226870) (lf 1684411688424226870)))) (node (node (node (lf 1335443) (lf 3260711) (lf 1099005865581510724) (lf 1335443)) (node (lf 237595) (lf 756683907470262288) (lf 237595) (lf 237595)) (node (lf 7084382990303170461848) (lf 95669054717996) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 123709622493385) (lf 1107994370387132486) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 110510650499205) (lf 3277175) (lf 110510650499205) (lf 110510650499205)) (node (lf 88858040197222780681601030) (lf 8264898033328603856920) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1153027620231151800) (lf 8264961099116549947444) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709958095064) (lf 1153002877996924942) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 87420906365067) (lf 1008895937332641822) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062952877763674252) (lf 94568469331996) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044945627757707400) (lf 9298113886230101524552) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 9076536757075279380502) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957885309074) (lf 109964249645128) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859493557) (lf 112160789856286) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470319301) (lf 738675560972320788) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153060608667254972) (lf 16376496244) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 130857723166808) (lf 11074084997)) (node (lf 103914386137229) (lf 7895990169053459496976) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564827) (lf 900814488709169196) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 82472499068936) (lf 1810587) (lf 1810587))) (node (node (lf 80396297311661228071944203) (lf 774698303698001936) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1384489) (lf 7379508360984463310872) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 12080234548) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 9002749776382260445198) (lf 1925351) (lf 1925351))) (node (node (lf 1140973577) (lf 810742501865848876) (lf 1140973577) (lf 1140973577)) (node (lf 1071961176664260750) (lf 864776895597117468) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871693) (lf 1135024762163740750) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 15570599972) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985504407) (lf 117660831105102) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772698647) (lf 7084333443002902364200) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 11007123492) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304157438144) (lf 1062950678135504932) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 4764852231) (lf 4764852231)) (node (lf 999886538786652302) (lf 9298023783451228373008) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559197) (lf 138550008840236) (lf 12953559197) (lf 12953559197)) (node (lf 8389369933) (lf 9002749773083725561864) (lf 8389369933) (lf 8389369933))) (node (node (lf 81000834017453136398098436) (lf 734172511369134104) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 128104447402121) (lf 109961363914776) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821732469624815622) (lf 12214452278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 15973122068) (lf 15638241477) (lf 15638241477))) (node (node (lf 10134659219) (lf 918829992434565166) (lf 10134659219) (lf 10134659219)) (node (lf 532525) (lf 116558702215196) (lf 532525) (lf 532525)) (node (lf 647241) (lf 882790748243132424) (lf 647241) (lf 647241)) (node (lf 13724936101521842143284) (lf 15839199288) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7896026205551489900678) (lf 15033172035) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015642742935) (lf 819747496393097256) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 882795697320525860) (lf 135804116164807) (lf 135804116164807)) (node (lf 3457291) (lf 140753058955300) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 129757942841400) (lf 1106053)) (node (lf 101715094462601) (lf 85771570872336) (lf 101715094462601) (lf 101715094462601)) (node (lf 11511025036863824265240) (lf 11274928168) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287332377) (lf 127555698122808) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125905692598437) (lf 702645109988229144) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 954858784151945262) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 1099008060578234376) (lf 6375989279) (lf 6375989279))) (node (node (lf 7527046286980775231620) (lf 918841536836894748) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3020201997) (lf 6641584557038233780252) (lf 3020201997) (lf 3020201997)) (node (lf 119310502125765) (lf 8265105220901695832128) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 101165136543766) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321931657349) (lf 918841539252813888) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 7084369466302363254814) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 140747891376140) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 15571026008) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 872488965) (lf 3244337) (lf 1044953874094030918) (lf 872488965)) (node (lf 1286299) (lf 6420241635954756255760) (lf 1286299) (lf 1286299)) (node (lf 864792845495894168) (lf 7084369473998944649260) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1008925627905638600) (lf 15973810331) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (node (lf 100617059377319) (lf 7084324427007554584600) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 7822284277342989189172) (lf 565315) (lf 565315)) (node (lf 140752589652184) (lf 15570419726) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 96217938927759) (lf 1134993975838007326) (lf 96217938927759) (lf 96217938927759)) (node (lf 3154468903) (lf 7822203199355556839452) (lf 3154468903) (lf 3154468903)) (node (lf 1663051) (lf 1008918473160114252) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1044936278686498838) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 112155421147203) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 8265105202209998159902) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 891797948303196180) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248936159) (lf 16510730358) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 17181819112) (lf 13221601413)) (node (lf 990895282651873428) (lf 810727102998806544) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 855787295240175770) (lf 7822338316140471222316) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728715) (lf 101164197019656) (lf 1728715) (lf 1728715))) (node (node (lf 11476787339) (lf 819734300642795536) (lf 11476787339) (lf 11476787339)) (node (lf 3825541159) (lf 7084369463003828371480) (lf 3825541159) (lf 3825541159)) (node (lf 125908377247941) (lf 117659824472116) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 1153040261392826382) (lf 1990891) (lf 1990891))) (node (node (lf 139277) (lf 918828892922937388) (lf 139277) (lf 139277)) (node (lf 3154485265) (lf 9298023790048298139676) (lf 3154485265) (lf 3154485265)) (node (lf 1062970472097464516) (lf 117661971955796) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131407344877742) (lf 17181212708) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782161559) (lf 963886874261880899) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 7895990182247599030312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 13288824902) (lf 65426915254295) (lf 65426915254295)) (node (lf 3260675) (lf 7969876235535350530084) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 303139) (lf 7896107262643771342864) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 7379517380278345973806) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 9002758780282980319240) (lf 15101305037) (lf 15101305037))) (node (node (lf 95118293049483) (lf 819744752580083736) (lf 95118293049483) (lf 95118293049483)) (node (lf 128105521160329) (lf 1008889885857792024) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035945575462789314) (lf 8265105215404137693238) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 7305649324896429572116) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161207443) (lf 11677491246) (lf 14161207443) (lf 14161207443)) (node (lf 335889) (lf 123155772080156) (lf 335889) (lf 335889)) (node (lf 630857) (lf 1098963530357309448) (lf 630857) (lf 630857)) (node (lf 139104664461525) (lf 17181376568) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759301653) (lf 16912449603) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 864783492666884136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 130852890828836) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162383) (lf 1044936279760240678) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 140753327554616) (lf 1597573)) (node (lf 119307280490633) (lf 711647911196475408) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107974297) (lf 123156577386536) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691760790363645214744) (lf 127556503429188) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 84122371432583) (lf 3514795) (lf 84122371432583) (lf 84122371432583)) (node (lf 125906229502117) (lf 86871619387416) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564847) (lf 1135002771931119662) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 7969669056758351577100) (lf 1827031) (lf 1827031))) (node (node (lf 43432789811215) (lf 10940022812) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739125901) (lf 8264898035527627112476) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502125705) (lf 138551351017536) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108474212521) (lf 15838920726) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117108257235077) (lf 963875879145439267) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025198314593337364) (lf 7896071241543333707806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 738675560569667598) (lf 48933972254741) (lf 48933972254741)) (node (lf 1024123) (lf 135254426697816) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1409392645) (lf 3178809) (lf 1099005865715728454) (lf 1409392645)) (node (lf 1286173) (lf 774698305979777040) (lf 1286173) (lf 1286173)) (node (lf 1007679) (lf 100067101294636) (lf 1007679) (lf 1007679)) (node (lf 1008925627771322520) (lf 17181819035) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 6198790635083801870468) (lf 3441021) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360903) (lf 8264916047727113371672) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 900818886755680308) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 17181032462) (lf 942183) (lf 942183))) (node (node (lf 783705509597364358) (lf 918826693899681832) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 96218744414351) (lf 7379508363183486566428) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772246155) (lf 117661435084876) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590605) (lf 140753058840598) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 30238650327059) (lf 1008918477656555596) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 138549069316126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 738675561106538518) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753999085758) (lf 17181884534) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10551816850382935736334) (lf 819734302253563920) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 11543363628) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 15570370568) (lf 1810525) (lf 1810525))) (node (node (lf 1155085) (lf 918841536031588368) (lf 1155085) (lf 1155085)) (node (lf 2751766537) (lf 864774696573861912) (lf 2751766537) (lf 2751766537)) (node (lf 8412634141899923931268) (lf 7527136373262611120182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 90169885884436) (lf 1990819) (lf 1990819))) (node (node (lf 79724123619464) (lf 963877534184423468) (lf 79724123619464) (lf 79724123619464)) (node (lf 385065) (lf 109961632350236) (lf 385065) (lf 385065)) (node (lf 8707854107422429315212) (lf 9298167937122211463254) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 15839051814) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488007) (lf 14228676692) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957911) (lf 6715425583125804515368) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 1949851) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3514795) (lf 1071965573971755044) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 10134610055) (lf 10134610055)) (node (lf 1351843) (lf 112159850332176) (lf 1351843) (lf 1351843)) (node (lf 9298023808193998979228) (lf 7822284274044454305838) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353237) (lf 1071957875511197704) (lf 16980353237) (lf 16980353237))) (node (node (lf 112709673787525) (lf 83568118751256) (lf 112709673787525) (lf 112709673787525)) (node (lf 1044936279962468488) (lf 8265096191712208519192) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1035945575395639430) (lf 8265042170506912530496) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041038983332) (lf 1062950677061763092) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46731190509587) (lf 918841538447507508) (lf 46731190509587) (lf 46731190509587)) (node (lf 3691421747) (lf 8264898036627138740254) (lf 3691421747) (lf 3691421747)) (node (lf 794697) (lf 698140415009931276) (lf 794697) (lf 794697)) (node (lf 1135041812513980628) (lf 15839297604) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48932092846103) (lf 6420151563962208682000) (lf 48932092846103) (lf 48932092846103)) (node (lf 1515577) (lf 7527172394363048755240) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 828753601303609382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178773) (lf 1044953871946547238) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597575) (lf 3326245) (lf 1044953873959813188) (lf 1597575)) (node (lf 972861642219094152) (lf 6715371526736136437776) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288703145) (lf 7379481350381815316524) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441764505) (lf 140750642962500) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 110511187370119) (lf 3195253) (lf 110511187370119) (lf 110511187370119)) (node (lf 8412526037914533249156) (lf 7084306412609045069848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744825) (lf 9298167915131978907694) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348696) (lf 15838838796) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 43433863667727) (lf 774708756708950046) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812884109) (lf 7379472334386467536924) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595131529) (lf 963880277192065096) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 6789140491931134230550) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136348821) (lf 918844280247222307) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025331) (lf 900806792127774750) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 972862741193359374) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141304224719085) (lf 16376463476) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 129757943103576) (lf 4630683653)) (node (lf 10478164980977407000588) (lf 7084333429808762830864) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548459) (lf 8265006130714777223212) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 81372987424776) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379454317793767399558) (lf 3383707) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8486322024707362447522) (lf 8264925054926368129048) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 109963242962996) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 7305649321597894688782) (lf 1925349) (lf 1925349))) (node (node (lf 1187857) (lf 1008913530189774888) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 819740899323330588) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167947789) (lf 14227767374) (lf 5167947789) (lf 5167947789)) (node (lf 1135037413930598604) (lf 101166076067876) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 87421443301523) (lf 116553870327875) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424645268) (lf 7527046293573482151976) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 891797948437413910) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249050849) (lf 9002758795676143108132) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 2617319431) (lf 2617319431)) (node (lf 86441664369572064459407374) (lf 864770298527350800) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107757) (lf 8265105209906579554348) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 135249057988616) (lf 6510321693) (lf 6510321693))) (node (node (lf 24740957888517) (lf 10939924496) (lf 24740957888517) (lf 24740957888517)) (node (lf 92919941079177) (lf 105563317338136) (lf 92919941079177) (lf 92919941079177)) (node (lf 47834058006599) (lf 9298023804341949300790) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 108861583835156) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731932296) (lf 810743601377476654) (lf 9731932296) (lf 9731932296)) (node (lf 4362444841) (lf 963856087936253980) (lf 4362444841) (lf 4362444841)) (node (lf 5302231113) (lf 698139315229851656) (lf 5302231113) (lf 5302231113)) (node (lf 2007157) (lf 107764488110136) (lf 2007157) (lf 2007157))) (node (node (lf 6715326495144419672198) (lf 14362632278) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 8264952085320225423400) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 16509788278) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227913) (lf 1153040262869221412) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355901063) (lf 3211609) (lf 13355901063) (lf 13355901063)) (node (lf 1351717) (lf 9298113855443775946768) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 7527172397661583638574) (lf 4362592287) (lf 4362592287)) (node (lf 16980353181) (lf 1071965572092706824) (lf 16980353181) (lf 16980353181))) (node (node (lf 95118293049477) (lf 13087473688) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468587) (lf 123155503644696) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 112163071557696) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 9002902902068126203924) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801187861) (lf 12080930868) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 8264916051025648255006) (lf 12282388627) (lf 12282388627)) (node (lf 12396644405983100600336) (lf 828747552983023628) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1135041811574325428) (lf 17181474884) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 48932092846089) (lf 684626313432203280) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558569) (lf 109962437656616) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 127554490163238) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 140753058971686) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90119) (lf 3490077) (lf 1153030368606601272) (lf 90119)) (node (lf 84122774184073) (lf 6715317483540607893520) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638497305) (lf 954855485617061928) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348761) (lf 882806692436803640) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 40134926082057) (lf 3473755) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274414894044026257412) (lf 6715317487938654404632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 918829986730311726) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 129757942448136) (lf 6510338079) (lf 6510338079))) (node (node (lf 7526974222789667537028) (lf 783715955829489692) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15771984011) (lf 8264852999531353325596) (lf 15771984011) (lf 15771984011)) (node (lf 4899512329) (lf 8265096213702441074752) (lf 4899512329) (lf 4899512329)) (node (lf 16577847527) (lf 1099008061383540756) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339626131) (lf 1008906383028650038) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140480991253) (lf 810734799580200990) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 130852286726156) (lf 16309215443) (lf 16309215443)) (node (lf 16577880279) (lf 134153707094086) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1597587) (lf 3309863) (lf 140753059217476) (lf 1597587)) (node (lf 253979) (lf 7895963147455695224848) (lf 253979) (lf 253979)) (node (lf 864792845495992488) (lf 7527082324569524437036) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123709622493337) (lf 140750777180230) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 92919001325701) (lf 3342711) (lf 92919001325701) (lf 92919001325701)) (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922748) (lf 100067638165556) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564942040) (lf 6051207674188580175886) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 96216999387275) (lf 10940039198) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 9297933718055750565916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262138234951729288) (lf 117661166649416) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 1153011674626949142) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230218758660702340) (lf 13422362691) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 963857187447881758) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 747682760227078164) (lf 117112149942421) (lf 117112149942421)) (node (lf 1139544861982818492) (lf 16510713974) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 1099008065946943576) (lf 13221568645)) (node (lf 121506572181645) (lf 95667175669776) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466539) (lf 7822320301741961707564) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 6789077433839769534472) (lf 1827027) (lf 1827027))) (node (node (lf 9597722763) (lf 774708755769425936) (lf 9597722763) (lf 9597722763)) (node (lf 2751782949) (lf 810731501045317656) (lf 2751782949) (lf 2751782949)) (node (lf 125907840344261) (lf 8265096207105371308084) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 1044943974731137038) (lf 1990887) (lf 1990887))) (node (node (lf 139279) (lf 819749701120606252) (lf 139279) (lf 139279)) (node (lf 1071961176664227982) (lf 7822284264148849655836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629957) (lf 15033172046) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 15839035428) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118208171548823) (lf 123158389325902) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508519) (lf 7379481348182792060968) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232775721031) (lf 11141341222) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 1071957877390245924) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3457357) (lf 2617434119) (lf 2617434119)) (node (lf 999903581552459926) (lf 7527172381168909221904) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980123837) (lf 7379508373079091216430) (lf 16980123837) (lf 16980123837)) (node (lf 6241755165) (lf 1153011673687425032) (lf 6241755165) (lf 6241755165))) (node (node (lf 86321394720907) (lf 774708756306296856) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716168319113) (lf 9298059816646293913624) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023060679) (lf 1135007169977630774) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 134150351650836) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013707411) (lf 95668451000366) (lf 12013707411) (lf 12013707411)) (node (lf 368657) (lf 9298113862040845713436) (lf 368657) (lf 368657)) (node (lf 794703) (lf 972862740790706184) (lf 794703) (lf 794703)) (node (lf 139104664576213) (lf 15973417016) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026205551422750854) (lf 15033983072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 7896026211044618059816) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 891802896575283236) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 130857722740772) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 130857454469176) (lf 1138821)) (node (lf 119307280507017) (lf 6198817656675055681552) (lf 119307280507017) (lf 119307280507017)) (node (lf 11511056563710483300376) (lf 116559507521576) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 48933972287513) (lf 130854233006136) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 79791760605869319544422404) (lf 3408225) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 99517145063557) (lf 8264843990133075312664) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 963865983540903982) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 140753327161352) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980976582788) (lf 89620667285532) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11068316684945203691532) (lf 7527028272577902870556) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147973) (lf 117660629778496) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 108861718052886) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339658901) (lf 105558351282211) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 7822239229252087496734) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 698139315632504846) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 15839461464) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1071975471858253894) (lf 1409359877)) (node (lf 1302683) (lf 7084324422609508073488) (lf 1302683) (lf 1302683)) (node (lf 864792845361676440) (lf 819749695416352812) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1008925627905638552) (lf 134155989114996) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 110511187435657) (lf 3375485) (lf 110511187435657) (lf 110511187435657)) (node (lf 96218610196615) (lf 7527046284777389129752) (lf 96218610196615) (lf 96218610196615)) (node (lf 581699) (lf 8265006135112823734324) (lf 581699) (lf 581699)) (node (lf 843877) (lf 15838855182) (lf 843877) (lf 843877))) (node (node (lf 96217938911371) (lf 774711505823563816) (lf 96217938911371) (lf 96217938911371)) (node (lf 4228243495) (lf 8264925057125391384604) (lf 4228243495) (lf 4228243495)) (node (lf 5302231115) (lf 13690847308) (lf 5302231115) (lf 5302231115)) (node (lf 1071986469458493610) (lf 1062968269382287382) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 30238650343447) (lf 112163272900684) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859460773) (lf 117658348077086) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771093) (lf 127553751908372) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248936127) (lf 2097390) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 140753864818804) (lf 11074183301)) (node (lf 990895282651873420) (lf 98965710602256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575925) (lf 7896125292435443646508) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 107761266884616) (lf 1728667) (lf 1728667))) (node (node (lf 13624270987) (lf 819744752043212816) (lf 13624270987) (lf 13624270987)) (node (lf 2751782921) (lf 7896026202248525037592) (lf 2751782921) (lf 2751782921)) (node (lf 117111747289221) (lf 123157382692916) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 140753058775054) (lf 1925315) (lf 1925315))) (node (node (lf 139273) (lf 918841537910636588) (lf 139273) (lf 139273)) (node (lf 385069) (lf 7527172387765978988572) (lf 385069) (lf 385069)) (node (lf 990904631520952460) (lf 123159530176596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986913395) (lf 101166210285606) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488019) (lf 1008922877850550356) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104703966975552176150) (lf 8264925063722461151272) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 14496784472) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326211) (lf 1044942876695887908) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 10134560903) (lf 10134560903)) (node (lf 319523) (lf 109960827043856) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 7896026214343152943150) (lf 12684992669) (lf 12684992669)) (node (lf 16980386013) (lf 1153012773199069192) (lf 16980386013) (lf 16980386013))) (node (node (lf 112710479093899) (lf 864780748853870616) (lf 112710479093899) (lf 112710479093899)) (node (lf 828755251310133384) (lf 10201186328) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 963880284776317062) (lf 123157516910646) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547845) (lf 9002749779680795328532) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 14161436819) (lf 14161436819)) (node (lf 532497) (lf 138548935098396) (lf 532497) (lf 532497)) (node (lf 794701) (lf 140747891343368) (lf 794701) (lf 794701)) (node (lf 139104664461493) (lf 108864805060676) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48929945346069) (lf 16913031292) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 7896071247040891846696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1098968479434702884) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211535) (lf 1071957877524463654) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 1153055657374416952) (lf 1138823)) (node (lf 119309428007061) (lf 86871082516496) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719529) (lf 9298167911833444024360) (lf 106115288719529) (lf 106115288719529)) (node (lf 12691792317210304249880) (lf 130855038312516) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 92918464454791) (lf 3539297) (lf 92918464454791) (lf 92918464454791)) (node (lf 6641602578041397330052) (lf 6346436649659320827928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564831) (lf 116559910174766) (lf 1564831) (lf 1564831)) (node (lf 14967038111) (lf 90169349013516) (lf 14967038111) (lf 14967038111))) (node (node (lf 25840603750411) (lf 10469531676) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915460010125) (lf 92369446043676) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147913) (lf 918844280381472840) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542600) (lf 15973138454) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136316053) (lf 12886237248) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025196665124454420) (lf 8265006123018195828766) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327403610133) (lf 747682759824424974) (lf 64327403610133) (lf 64327403610133)) (node (lf 2072701) (lf 17181638744) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483134469) (lf 3211577) (lf 140753059233862) (lf 2483134469)) (node (lf 33537050976269) (lf 8264916043329066860560) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558540946620442) (lf 9297978762848117375020) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 76974940848136) (lf 778333) (lf 778333))) (node (node (lf 7379382255801213173892) (lf 3473789) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875364007) (lf 94568200896536) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 7822320306140008218676) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 6125057700878335901710) (lf 843843) (lf 843843))) (node (node (lf 783713206245908618) (lf 918841537642201128) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131403384971431) (lf 8264952078723155656732) (lf 131403384971431) (lf 131403384971431)) (node (lf 1053954476615417994) (lf 123158993305676) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590573) (lf 130857722626070) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830836371475) (lf 1008918479804039244) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759956) (lf 6420241649148895789096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 747682760361295894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753998954686) (lf 7305658340891777351716) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 10551960965571011592206) (lf 100065222246416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074909) (lf 1135001672419491884) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 15838806024) (lf 6510321749) (lf 6510321749))) (node (node (lf 24740957888523) (lf 79170072240144) (lf 24740957888523) (lf 24740957888523)) (node (lf 31338833158153) (lf 7822284261949826400280) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 7896071254737473241142) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 91269397528596) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79724123619464) (lf 11544059948) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362461201) (lf 9298059818845317169180) (lf 4362461201) (lf 4362461201)) (node (lf 1062970472097415308) (lf 138552827412566) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577880243) (lf 15973269542) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171532423) (lf 1135023665269669972) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015777091751) (lf 7084360464600666636328) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 16375832692) (lf 119311441748167) (lf 119311441748167)) (node (lf 3547567) (lf 1153030367264423972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 1368227) (lf 9664315408) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 7896071250339426730030) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 1044942874816839688) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293082253) (lf 954852741401444376) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044936279962452104) (lf 116558433779736) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 9002839851673342902292) (lf 1892455) (lf 1892455))) (node (node (lf 29139004497941) (lf 954862087988478004) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 92369580261406) (lf 12282405043) (lf 12282405043)) (node (lf 6510157841) (lf 10403020812) (lf 6510157841) (lf 6510157841)) (node (lf 1135041812513980596) (lf 15973515332) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31337759285257) (lf 6641512492847125954576) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558581) (lf 900812289685913640) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 882796796832153638) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195157) (lf 1153040263003439142) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 1071975471724036164) (lf 1204363)) (node (lf 972878684850667668) (lf 7084306408210998558736) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288703129) (lf 783720898397323308) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622509769) (lf 972886381565771846) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 110512261111943) (lf 3277173) (lf 110512261111943) (lf 110512261111943)) (node (lf 8412526040113556504708) (lf 7379454317788934766616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 138550143057966) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345490649) (lf 135249326424076) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 81604190059559036492267526) (lf 819744752982736926) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 846771849111306380) (lf 7527046286976412385308) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906121) (lf 13422411848) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541313192) (lf 7305649325995941199894) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 117110136283269) (lf 918844288233209928) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 7822320294045380313118) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 127553751859214) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141304224653501) (lf 16510681206) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 130857454731352) (lf 4630814725)) (node (lf 10478164998020038606868) (lf 7379481334988652527632) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548443) (lf 105564659515436) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 7231790284410349322248) (lf 1827037) (lf 1827037))) (node (node (lf 7379454317793767399556) (lf 734170311808974864) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8486285992611741450374) (lf 95667712540696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926090784102505085681668) (lf 8265060178308352278580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 7969732108252646506510) (lf 1990885) (lf 1990885))) (node (node (lf 1140973581) (lf 11275624488) (lf 1140973581) (lf 1140973581)) (node (lf 855780147877691534) (lf 8264961085922410414108) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249052438445024641036) (lf 1135023662652096590) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1135037413930598572) (lf 107763145932836) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 100615582834835) (lf 116561319460942) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 8264916056523206393896) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 972862741730230294) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249050817) (lf 1153012775078117412) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 4764803079) (lf 4764803079)) (node (lf 105014031999119) (lf 7822284257551779889168) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107741) (lf 117659287601196) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 17180983304) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217805837) (lf 9664225296) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402149) (lf 9298023787849274884120) (lf 128104447402149) (lf 128104447402149)) (node (lf 56630687899719) (lf 900819986267308086) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778560549) (lf 118757188632596) (lf 6778560549) (lf 6778560549))) (node (node (lf 1204243) (lf 819750800632234030) (lf 1204243) (lf 1204243)) (node (lf 3020234769) (lf 10469621788) (lf 3020234769) (lf 3020234769)) (node (lf 6510207053) (lf 10402988040) (lf 6510207053) (lf 6510207053)) (node (lf 68727329169461) (lf 108863999754296) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7895918115861830975622) (lf 14362001475) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669463) (lf 98967321215016) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 2097307) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260681) (lf 129757942677540) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3277145) (lf 13356032135) (lf 13356032135)) (node (lf 29140078370853) (lf 117657408552976) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 7822320302841473335342) (lf 4228309039) (lf 4228309039)) (node (lf 9298167940976408625308) (lf 1153030365385375752) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 112710479093893) (lf 1134996726496591896) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611234443) (lf 9298167903037351002136) (lf 11611234443) (lf 11611234443)) (node (lf 5973286983) (lf 963875879145553984) (lf 5973286983) (lf 5973286983)) (node (lf 16040927463) (lf 1153030366190682132) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980840614172431630340) (lf 12080144436) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308953267) (lf 94568603549726) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 882790748511567884) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 118760544075846) (lf 2023543) (lf 2023543))) (node (node (lf 10330573011789929414664) (lf 7895891089861657165840) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953558553) (lf 7822338313941447966760) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348821) (lf 130853025046566) (lf 53332287348821) (lf 53332287348821)) (node (lf 3424537) (lf 130857722757158) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155659) (lf 3522845) (lf 1044953873154506808) (lf 155659)) (node (lf 101715094462613) (lf 7084252365015470014480) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953443865) (lf 963862685006020648) (lf 35737953443865) (lf 35737953443865)) (node (lf 48934106505241) (lf 891813891691561016) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 79790579942186610048679940) (lf 3490139) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413531813) (lf 7084252369413516525592) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 8265060175009817395246) (lf 12953575583) (lf 12953575583)) (node (lf 6376054863) (lf 1099005861554978824) (lf 6376054863) (lf 6376054863))) (node (node (lf 7527046280383705464964) (lf 810737553593761820) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 86871887822876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 116561118134336) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 140753327259668) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108525670547) (lf 12215148598) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638464533) (lf 8264952079822667284510) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1098963530625744908) (lf 14430134419) (lf 14430134419)) (node (lf 16577880247) (lf 135253218738246) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 1099008064604766276) (lf 7158066364012550996100)) (node (lf 221203) (lf 92368640737296) (lf 221203) (lf 221203)) (node (lf 864792845495992472) (lf 8264952087519248678956) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311307448473) (lf 127557845606488) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 110511187370117) (lf 3449251) (lf 110511187370117) (lf 110511187370117)) (node (lf 88859811120682653817520134) (lf 6420241640352802766872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441922744) (lf 7527136372163099492404) (lf 140750441922744) (lf 140750441922744)) (node (lf 140752589668572) (lf 90169483231246) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 87420906365063) (lf 10603749406) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062952877763625100) (lf 7379481341585722294300) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044953874296258696) (lf 123158724870216) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943819) (lf 1044926383081701398) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957683957892) (lf 13423370312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702591025317) (lf 10603839518) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007239381) (lf 828747553519894548) (lf 134705007239381) (lf 134705007239381)) (node (lf 17249001711) (lf 2097388) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 1153055659521900632) (lf 10000375941)) (node (lf 846763051944411276) (lf 7084360451406527102992) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466523) (lf 7896107278036934131756) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 90169080578056) (lf 1827019) (lf 1827019))) (node (node (lf 11476770955) (lf 783715955024183312) (lf 11476770955) (lf 11476770955)) (node (lf 31338833174565) (lf 8264952076524132401176) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713432342661) (lf 116560312827956) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 1153030365788028942) (lf 1892547) (lf 1892547))) (node (node (lf 1140957193) (lf 864785697394393132) (lf 1140957193) (lf 1140957193)) (node (lf 3154485289) (lf 8265006121918684200988) (lf 3154485289) (lf 3154485289)) (node (lf 121509793800333) (lf 1135030259721961550) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 134151425392676) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834823) (lf 639043) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633159703) (lf 7527055300772736909352) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 12349300792) (lf 65426915254343) (lf 65426915254343)) (node (lf 3195139) (lf 1153022670682914852) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3178833) (lf 4764917767) (lf 4764917767)) (node (lf 999903581552459918) (lf 900799095546380304) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058221) (lf 8264952088618760306734) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1044926382142177288) (lf 8389369885) (lf 8389369885))) (node (node (lf 95117487743115) (lf 783715955561054232) (lf 95117487743115) (lf 95117487743115)) (node (lf 128105521160357) (lf 918817892102406168) (lf 128105521160357) (lf 128105521160357)) (node (lf 118210990497927) (lf 116560447045686) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 135249863294996) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161191059) (lf 1008901984982138926) (lf 14161191059) (lf 14161191059)) (node (lf 4362412049) (lf 117658213859356) (lf 4362412049) (lf 4362412049)) (node (lf 6510206993) (lf 127553751810056) (lf 6510206993) (lf 6510206993)) (node (lf 139104664576181) (lf 134152767569976) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1253401) (lf 1135030262339436640) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 8264961092519480180776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 972867689868099620) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195149) (lf 1099008062457282596) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 140753059119160) (lf 1204357)) (node (lf 119309428007063) (lf 6420178585559972954128) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719541) (lf 8265105207707556298792) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287234073) (lf 891820488761327684) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 79791760605869320014209030) (lf 3440993) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 125906229469349) (lf 85772107743256) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564855) (lf 1008901980485697582) (lf 1564855) (lf 1564855)) (node (lf 1843423) (lf 140753461379080) (lf 1843423) (lf 1843423))) (node (node (lf 1171471) (lf 107212853329948) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 756690504540028956) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 123158187999296) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 118757322850326) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525703317) (lf 105558351306816) (lf 117108525703317) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 8264961087021922041886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135158341) (lf 698140415144149006) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 15973679192) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 1153040265150922822) (lf 2483101701)) (node (lf 1269907) (lf 7379472327789397770256) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 7896026213243641315372) (lf 516157) (lf 516157)) (node (lf 977398781112287384) (lf 17181769883) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 110512261177481) (lf 3391869) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005338443943) (lf 774702704026288152) (lf 127005338443943) (lf 127005338443943)) (node (lf 614467) (lf 105565196386356) (lf 614467) (lf 614467)) (node (lf 942181) (lf 15973072910) (lf 942181) (lf 942181))) (node (node (lf 96217938911367) (lf 878296496611885096) (lf 96217938911367) (lf 96217938911367)) (node (lf 3154436111) (lf 95667980976156) (lf 3154436111) (lf 3154436111)) (node (lf 15772262603) (lf 1135019264605536332) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 9002983967960930648086) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47830836387863) (lf 954875276826345539) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 123155906297886) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 130852286791700) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577847519) (lf 135256305746036) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 134156392431732) (lf 13221666949)) (node (lf 8117414155484147122316) (lf 7084369458605781860368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 112161729380396) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 108860778528776) (lf 1663131) (lf 1663131))) (node (node (lf 13624500363) (lf 864780748316999696) (lf 13624500363) (lf 13624500363)) (node (lf 31338833174537) (lf 8264961083723387158552) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172896167502018) (lf 9298167918430513791028) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 82473304375316) (lf 1925283) (lf 1925283))) (node (node (lf 79724190736521) (lf 94563234840611) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362461225) (lf 900805692616146972) (lf 4362461225) (lf 4362461225)) (node (lf 1062962225558880396) (lf 138552693194836) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577896691) (lf 118758396592166) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532435) (lf 14228414548) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407757334) (lf 95668786282536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103366625961301253300994070) (lf 1900699) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3350935) (lf 7969885242734605287460) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 11208302727) (lf 11208302727)) (node (lf 352291) (lf 918813494055895056) (lf 352291) (lf 352291)) (node (lf 16980091053) (lf 8264961095818015064110) (lf 16980091053) (lf 16980091053)) (node (lf 15101304989) (lf 1044936277746974728) (lf 15101304989) (lf 15101304989))) (node (node (lf 86321394720901) (lf 918841536568459288) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044936279962468516) (lf 1134990677303214104) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1035937878814244998) (lf 138550679928886) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 1153011674492731412) (lf 16443547813) (lf 16443547813))) (node (node (lf 7748434236364146507923) (lf 819754099167117364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908652483279650832) (lf 7379454321087469649950) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 6510190609) (lf 698136016963354636) (lf 6510190609) (lf 6510190609)) (node (lf 139104664330421) (lf 118760409858116) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31337759301641) (lf 5829855753602429288464) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 8265006128515753967656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1107975678689460260) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244303) (lf 1153022670817132582) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 1044943978355015748) (lf 1204359)) (node (lf 119309428007049) (lf 6346436645261274316816) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719513) (lf 138549740404776) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509781) (lf 1098986071620747332) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 110510650499207) (lf 3285391) (lf 110510650499207) (lf 110510650499207)) (node (lf 8412526040113757855906) (lf 6641584554839210524696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 117659421818926) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 101164465455116) (lf 1826975) (lf 1826975))) (node (node (lf 43432789794827) (lf 13087506460) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304812884133) (lf 6715389547731715719196) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906181) (lf 7822338331533634011208) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108541542568) (lf 135249997512726) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516339626117) (lf 12885450816) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740197) (lf 105563719991326) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 828747553117241358) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020088513050675216444) (lf 1933544) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630618117) (lf 3277113) (lf 140753327669318) (lf 4630618117)) (node (lf 51129237020685) (lf 94567664025616) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564861) (lf 864785691690139692) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 9076428662987640897544) (lf 761939) (lf 761939))) (node (node (lf 7379454313395251101828) (lf 3506557) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427527) (lf 7084333434206809341976) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663171) (lf 7896107282434980642868) (lf 1663171) (lf 1663171)) (node (lf 843811) (lf 6789140487533087719438) (lf 843811) (lf 843811))) (node (node (lf 783713206245908614) (lf 107213658636328) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403384971407) (lf 98966515908636) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 9298167931624653324364) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 140753327276054) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47832447049751) (lf 13690830915) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 7084324435803647606824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 828747553654112278) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753462083774) (lf 1044926384021225508) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1006706695) (lf 1006706695)) (node (lf 10551960982613777399830) (lf 9297978747454954586128) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107765) (lf 116559775957036) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 15973023752) (lf 6510321741) (lf 6510321741))) (node (node (lf 24740957921293) (lf 107212048023568) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825541129) (lf 7896071238244798824472) (lf 3825541129) (lf 3825541129)) (node (lf 8412670172895966150788) (lf 8265006136212335362102) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 101165002326036) (lf 1876069) (lf 1876069))) (node (node (lf 9731948684) (lf 1135001672419213347) (lf 9731948684) (lf 9731948684)) (node (lf 532527) (lf 112160655638556) (lf 532527) (lf 532527)) (node (lf 5302214727) (lf 138553498501216) (lf 5302214727) (lf 5302214727)) (node (lf 16309182643) (lf 135251071254566) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782210711) (lf 1135023662652096579) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091735) (lf 7527082322370501181480) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415315) (lf 16509747227) (lf 135804250415315) (lf 135804250415315)) (node (lf 3178761) (lf 1044953871812329508) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 13355835527) (lf 13355835527)) (node (lf 1400995) (lf 1134986279256702992) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 8265006131814288850990) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 1153029265873731592) (lf 16980353229) (lf 16980353229))) (node (node (lf 112710479126669) (lf 10939990040) (lf 112710479126669) (lf 112710479126669)) (node (lf 1400875) (lf 8265105198911463276568) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 918839882334961728) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 7305793440084505690132) (lf 7986798663) (lf 7986798663))) (node (node (lf 46731190542357) (lf 963869287243235380) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 6715389548831227346974) (lf 12148170899) (lf 12148170899)) (node (lf 598033) (lf 738675560435449868) (lf 598033) (lf 598033)) (node (lf 1135041812513849524) (lf 134153572876356) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 48929945329673) (lf 6715299469142098378768) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813353) (lf 7896107275837910876200) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 891803996086911014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277077) (lf 129757942693926) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335435) (lf 3211559) (lf 1153040265016705092) (lf 1335435)) (node (lf 972878684850667656) (lf 7379454313390888255504) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101716973658265) (lf 7822203208151649861676) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709622509721) (lf 127556637646918) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 84122371432581) (lf 3162487) (lf 84122371432581) (lf 84122371432581)) (node (lf 1368103) (lf 7527028270378879615000) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 7084369478396991160372) (lf 106115624304824) (lf 106115624304824)) (node (lf 141302345474265) (lf 7305649320498383061004) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 81605370723237347941498886) (lf 918823944785068062) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1062952877763674276) (lf 774704903049543708) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296258756) (lf 1135017065582280776) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108407095464) (lf 1044925283570057238) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 6641530511650192507012) (lf 109956397858851) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447589) (lf 109961766567966) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530437) (lf 130852286742542) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153060609204256956) (lf 2097384) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 1099005866923688024) (lf 9463472261)) (node (lf 10478164998020038606860) (lf 7527055287578597376016) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 9298023798844391161900) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 7305577260705321746440) (lf 1810643) (lf 1810643))) (node (node (lf 1138699) (lf 756694357259911184) (lf 1138699) (lf 1138699)) (node (lf 8486322021408760414342) (lf 6715425574329711493144) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 112162266251316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 1044925283033186318) (lf 1876163) (lf 1876163))) (node (node (lf 1140973581) (lf 1134999476013858856) (lf 1140973581) (lf 1140973581)) (node (lf 1071961176664260774) (lf 100066027552796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871749) (lf 1008923970718318670) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 108862657576996) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118207768879251) (lf 117653516173347) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772796967) (lf 94569274638376) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834291348) (lf 127553751924758) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248821441) (lf 7305739405685070168100) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1543626759) (lf 3260743) (lf 1543626759) (lf 1543626759)) (node (lf 122606218043535) (lf 8265006115321614434320) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559221) (lf 123156845821996) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 1044925282630533128) (lf 8389369941) (lf 8389369941))) (node (node (lf 81000833945388945089052676) (lf 13087408144) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716168335497) (lf 900803493592891416) (lf 101716168335497) (lf 101716168335497)) (node (lf 98530627489893313900199942) (lf 8265042165009354391606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906709733) (lf 15570468884) (lf 15906709733) (lf 15906709733))) (node (node (lf 1543675923) (lf 864786796906020910) (lf 1543675923) (lf 1543675923)) (node (lf 368681) (lf 1134992876326469660) (lf 368681) (lf 368681)) (node (lf 647245) (lf 738675560167014408) (lf 647245) (lf 647245)) (node (lf 13724936101522781667380) (lf 118759604551736) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 7896026205551489900690) (lf 14362894422) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 100617327796375) (lf 7084369471799921393704) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 747687708499165220) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 130857454305316) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 123154966773776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 8265042160611307880494) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 1044953869933281288) (lf 1826911) (lf 1826911))) (node (node (lf 112711552835717) (lf 1134990677303123992) (lf 112711552835717) (lf 112711552835717)) (node (lf 15772000427) (lf 138548666662936) (lf 15772000427) (lf 15772000427)) (node (lf 4899528713) (lf 1008911876090347584) (lf 4899528713) (lf 4899528713)) (node (lf 16577798375) (lf 9002983966861419020308) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321931657363) (lf 864791188308672547) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308920467) (lf 8264925058224903012382) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 891797947766325260) (lf 14430150867) (lf 14430150867)) (node (lf 1684411689229533238) (lf 15570878534) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 10330573028832560988180) (lf 83572547584016) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772715033) (lf 7896125290236420390952) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106603593) (lf 1098969578946330662) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375389) (lf 1099008062591500326) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p33390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeda8efc66923bb1a3435150d980fa43628edc1c50d2a17ca8ecc5dd09d5475e3718714a3ab123c3da41e383c63b5c0fb8f5e83c707d40fd8edc83bf078c00b81dea3a710048e651d19ca63d0c16a8f609f633ec47a5838d1dd1473e139804905292b2e20283f708022b2a8e6cac9080e32ba8e5d1cb1dba3d7c0f58f0ea397472c76b81f31d9d472e0fc81ed1e1547260b1819ea1071d745b1477b8cd2188c35147778ef61af43bb4745803a03b484147418e8a1aec3a04829916a226441451c78cde471634786a2a3871bc414e51c18b4a19428dfc0c5020546f63a7877484cf10f421b869104cd0b062468491058146ee24583e6a373058c0ee51b78ad215e42b88d2aa36b058c0d251b383360ed28d8c0c5020d46be858844b0eaa0e028b5c43522d622b284fc22d213e19428d6c70d058143ce24290f28d5712cc334866b09ad1aa6355863d0d5120f621a884b107920c64538830849b08ac12651ab8d221a8a8d4c0c50209469e118822b020946962c08758913722ac44d51a3818a04c28d0c27705fa009a8bdc05d22f5467e8338421033d46761e282a6a337121424f519980321b528cbc6fb09c312b42705195895a01a4271489d912e22728c9c3750895464621e84490639463e02781a0a31b09d438486d4a3170a9c8c4c81d0fad461e0b585d90b15461628d8714a307055c05d518185be1c2403782bc9c6f052c0a68e36a2ff022c409c81322fb22ac3ec482b914220aa433d16910cd45ee25684e1011645e642c88a90fad45de00b801d026145d617d833ca2e722cc436c8a710d945c62598519008a13528b7c5170e2945b637e8716a2d722ec41c44bf895612fa8b4c8a910b1459e7a882c51e854596321864f0a99001600280e0850309ac14049fd80da02d24fbc33d0e9527be4fe89f7036e27ba8b1c2ad0e95458637e8714a2bf1d2c17d844aa2bb1d44328515b8ede1e828acc1630341455e0e2869504d1043634b84950f6d0426084800d021941f6246907ca2ab19c4261854ca2a71a4c3c787b4a2a3089423f81ad04ad453e1128481023609623b2c76b0eca1b528a6c45b0f31452e4488893108d09961168264a293122434787bf0f6a1c14232866d0f461c840d451478d1e1efc8a2c4890f6d17462e887d1101912a633b87a283531e843d1874f0dce1b520d1c1a3001e06a2253c27300861bbc1d382e5053502f62548437094d02ee05e800b0175450e02784d0a283007400b869502611f263ec87c780121f243e3513f8e4e14d2279c07b09e51ff645387fc89e712d42f6870b09e544f624987b8a2771b8c26745af84ea0f6417082be8b47168c2d78650a2731b8438b513786fa112a89ac6710aa144ce1ba83e8a263013c0d2512f803a0772896c16303c120de44b8836a25712cc1398051004d44a62bf8650a24f1ba42a284cea24b143488a51238dd2151426b512185f60c723fac8ab0fe9447e6cf8650a23b1bc402884d2a23722ac40951198e9e1e4288bc3f5152d4456380910ea2270594225481b809a0ebc0d247cf8f9e206a888c02701a308c4068487d912e21f286ac0cd0261202686a880889db12d4276510f896a13ba886c7070e1e0cfa882c4b52209442e1448026a21300740f250f9a1f22022883c2c10e121c343dc51058e1e13ba881c70d057d440613a82c0a1ff05a40ed50fd82c6076a82fc66f20bd43ee236824aa1f322ec44541878332061c01350f78306064c01350f58d961dd2879c2fb0685092e33a824aa1e319c42db50ef8e1643b625a84f2a1d7108485c50e9896a1c3c27950d38456434a873c2750e1e0b02872c4630949438e2bf85bc8fd322843f450e188ca1292868c22b21a11fde44b87f6a1bf1d3c3b950dd8cd6153286dc8ab109d436638782be90e322ec43850d79002223286ac8bb11591f463e88874a18b08ac86250d38cf24346231824c90ab21544448818a19f1184857487b909e22ac43d50618cf24182866c82d114e200a862c67b2189432e17d90a2a19308b41188130a18f0db41ab8a3ca18b11c412650c38e421cf2860c82d114e22ca85fc2fb067d42f637f87148e3f1b843ba86c50e291c7638e86b90e3d42ee3e988b6a127116484950b988c2127a85bc421093d42d620e9064a16703f412650b184ee09e422550af85f60c8a856c5310ca142ae23787390f4941fe3c9907ea15301cc09850a7a1121262852c843100322c440050a3850e4286233831ca13f05ac132509d896e12e4328509b8afa174284cc0ff05220c9284bc397211d42560b8875b0b71424e3338798a1230dd48474b5588a2113c5aa508f85f6119c225508d8446199c11e508b86c60db45175089915e210a843c469031a416a842c4670645420e126824908d20692840c419043d41fe3338796a0fb08b40e18264a0f71bb426a484990222076454881c826f046c7574135826a005409b47d58faa212283ccce107ea32ea83bc163004d41d60658322a0e708b413350718afe16e2837c36d19e922be45888aea0db01ac098506b908241a645d8808a0cf106c832c45f093d418e17d8467063d4186115810120bf11b412648058d061a145d347d38fa62012125c22b031e092a82ec6cb0d8608b413281c503861e4282dc22b04954166111865b089e08f282bc2250d0a11ec12b505581620882829c52f0a9541462b2856d1a59) (ReplayFast.packedGroup 6 0xef435a81e102ba1f1a8e9cf4109fa3cfa8c5c0e5004d45be95386fb065e42ca8a6c48d22931a4483951078cde0922760c5591d8142ce43188270549424e1658fb69f971c2415e4fc99f923f3c27b8fca9f93140c27e8fc891770ef40ef48b18fee0022455c70f09e122a638084f0914f427493f47f980b61fe2451c2cf23152266034924c912f09d4883489380b6483a448c065246d222625691ec910f125c8e948858f264532440d149228d21fe371916e847b088c11e4253844a094a12cc22504b10a1633c90b284d709ac142427f84d609fa141c26b050508fe111823e8483088c1204239844608e211dc223047512f625584bc84b7089412d4257844a095a12ac22504a90aa613682a8854709b415144e3895a138a152c26d0549212e3c990928f2f1e4c3cb44df895a137a3ccc7930f31203e425880e900f212c40347e391261f8a0b0c89302c120fe44988908f9b20fc3e647e1907e1f82430c88910c1030e44c80c290cb2264432482d914e20b23e5c8b10f951fc645d87f0905f22ec417483b912e228a3f3c8ab0fcd1f1645487c48c77221431d47f190fe18ea3f1c8870c751f2e440863a886b20ec21a41618fe20582061c7e3018500263e580088f8b1f1400447cd8f9a00228fcc79b0dce47e2954c6cb0e794a9e37d80690ab21382924c22b24914a9638384eaa54719bc8d552a18c2e477a8f0c21723c1484e0349212877712d41dd42c184ea0b028e1c2732385460613a9180a30f12e48c3519780d2465a8abc22d22ad44fe25b913ea29f1a2c8a751438966450a94fc4852171449e2599126a24712cc891513b896644ea82fc22b20bd05be117816e860f09dc18342bd84ea0af215dc275057514d625b8534848f08ac123424984560922127c22b049d0a76139829c853709cc14d429784e60a5a14cc27305310ae613a82b889a312cc26844d78966135a278c4b509e10e0613c83808b1712e42c5429584e60a52131c22d04c509a6116826884c308b4130507f88ba41fa269c4b309a5133e25984ce87cb01e41f2526d8e1649b22d7c0790b5d454e2479152a1cf01f4873511d89664472855c67721554a7603180691d694a6e222844107d14a660dd8026a52f048c01343278cea0692190c32108760c9a43dc50f221d18568fa887b0c294a5603890eca5270c6c225529180e24a3e383910ea51b1c8439d522d8dd248b2945c6910c6142462459090a51301bc16f9222904f20fc41352878a6215421e8c3d108954a16022851907dd440e059800d02650f9613a83e522054a0e13a83db0e1a0aea3a2c6790e89488e13a9222a3b31c2c8ec486b916221aa940c38302f949e62569278a4ff4574328816b0b1549f603e90e8a38316c48e044c189561302153c26d054d46b603c827507ca46b286cc27521b149ee01681f7011949e62e484e2a4ef16ac10a862e91071c3c93948758c7621d44538882a1b30f6486c527581921942939c07721d949c60a3808aa4471c3491145e78f0602322f1c5e70bc549be38084f5221d479e03d91e6a4db12d403d85ed09e106e603281b8a4d719c42dc52698e0213be25a807109dd499e3048af48fd722a43f543a1841e0e82932c01d027148463719210a4c70c0419e52618d1e1a9a908c5ab242120e645d8839086948963809224a4bf057c0f68593007605f292ec4670771483e13682cd241d49362e4924ca44f1b7c913525b8d961d2a926c4ad059e1bec92683c3242521e6244906690b3216445488790c25496625a87010a2a13ba92bc27521b1495610280b88b7f010405945bb8b7618fc2df5253871627d2928c6e122d9493e37f911889ab12cc26a524da3fe138a925c4e1023e1fbc42e52498cea0922923c717248b1aec3a552438dc2490637f8716a47f192c32385eea47b111419e523b88760cf291cc70305c648a628d9228a46f1ac435683c3054d48b6259804b24590e862f083dd03bd0e661d0839908954676136919ca46b1d5422551e78e0212d428891e6a4671b1c3648026a4630ca409951ffa3fe2182917c4b50dbe012c286922d8a92134a915c5470a821942912c6e32449178e2f18650857f09d415f489f9152227a914c6e30e35467637c919ca44f1c8439f40918926112a047c08f00020242912c50d0e29488e1ed82bea44312ac01884c0a43f1c843a5512d840e44b290ec6fd0e9548462599210a3ef47dc39d517d9002202a427c30308951e0e8be884e8eff1e0c359877ea43700c48fa521984da1be41e382a6a42f1c0490ac4b50a2213ba908c04f2421484e13686fb054d16be38185aea423145c26a518b84da07bc1e1918b011d483e19782a4a41b12b437b85c709c5482e24a92098d2e0992903c00b00361bb42d484d4a40b16ac0d05203a1b6216a900c7910e0a451a8ffc889104947f6323854aa3f7176c2ec8650a3f31cf48fbc6cb0ee547d625586d90b2213022fbc79d089517d62fa86450bed441603e9104a3e7186c8f8c57f0be547be37685a922e141ee259907aa3db1bdc2e684e28fbf22243ef43ef841a01b405c43ed87da10fc1f751eb8dc21c6a8f4c4892169228641087ef91421fba8f3c5df09e14796007800b03b5478e00581dc8ff309b416782a523120232275c4b509d506e6136815f03d60f0c15381b91046225c3fc51e185d6147405d43bb80ee13ba1dbc3bb0872)) (q (ReplayFast.packedGroup 6 0x3c260b1929723713a9e19d8fca998312341f548bb80ce49e2001c0031d4d20ee20b849e8e4b0c4c39282508943120c250477f86ea0ec208ec3030da9000e08e80031e8214747a145b38b66135a001cf3f09b2000c037811d09ea17ec45d8f1d0976147c38182bf077a051441d92890efe3d2241dc11d00063cfc26c88bb0bf63c7425d851f1e7601bc38182bf077a17ec26c84f50efe3d241f28cc11e1229f40f980ad15f11dfe031920d0b8e217c41d877e9e3b047479e851b1e8522ee1718f4287df1b0c39d43c78746127421642a98e52094606383068243122425240039d4e3ce40a28f3f07de047427a8f430a3a146c79e8f4100c64a9c43188270df60cbc15483bd0ab221743f78121023e000c42d90db23ea3c241e38f468243048412888bb05513ae637e8ed087df3ce479f811d09ea4a9c42f887d07de085c10582111d72146c7a084f51e7a3c242e48f1d1da53ae610b84d91d723f5a1f7c11d1e7e15640a280ad07de288c1658f3a9e7f04747a185151e7d3d1e7a4924f1e8d3c762c981ed0c253bae2c984bc9da31b7c38b4ec3891e112a75fc80120b13aee21d824c9d73082c95b85fb198235021e9c3d303c13ade1d485b49d6b1c1c87643ef823a13d416180a9015e02c404e83ef0a3a14541758eb71d6a3ed40a2924c9d6f3a9c0a2832f1d42237c4ff88db148a3efc7e78eeb03e63c740b191b903c2009c246926287df0fbc08e4ea58cd216da1f7c4f505863afc7db8ea107de3f42750c06122dd0fbe04e83ee96df1254525c69720e522ae335854a87df43b43838fde83730ef40f0411d9d4e292c03783ef212604741f781b914963c7c03788ab16de3cfa68dc18902dd292e7538a4b07de04740dc8f0916df15645b78ade97c31b642604a4b94963f4c79f4b6f9a3606c40d78cdd1da22e6a525cea7023a06e478f83ef16de459c5258ed115392dbe94581b9256e0b0c8594a9d953a2fdc0d78b6e94972a745fb81b117c1267e19782a483730fbc52581b91d6a01bc4558eb91d7e011417180b88373292c75f871d023a292c75283ef133e3afc7e98eb924223a848f78ec31d761bec16182eb1d6e0edc0f5838b0372136c562509385c602e401f91829f9b10dc1f84a4b94961c747a14f21808a3af637184d2949704749458f4307de267c0a292371e120bac75e91ef24220edc79d8ed314963d1a74ac6470d4d292e0f592529143051445045758dfe1c6a1f7cea71e42085c109928b0aea0fbc01f811d1e86292c0558f3f0ab23a5438191eb076e3b4c7a38cb307163cea74ac5591e763ce416590b29497085c5258f3f0ab23c2479d8f3905963a527e4c46320b53c86753928b0aea3f22768c48d04c13a561e192aa99834ac479f4a6b86ee05ba2bacfcd0aea3a9a525c2e300de02da2bad28b0aea084c8e94575a5160fbc01f811d133e085c8f783b71e861b8c26a8625247229ac79f8ed31e763ce47a3855907860e2c6608ca10aea0fb452586ff015648a2535c3b71e3a3b442ac8cc2933f4a2c8e947cda1263f021f7c3ef1d4d1ad633c824887df3a5408e83ef14d6084c7e692b525163cf478480c1006e14ec95b84ab00be346c4cf89a114ce268c04f80931e422e6c0da8f3f0f8a1f3442688630d694af635684be9f9b4a2c75ecf3f09ee3cf2535c3ef1f9a3afc75e8a6aa57719c495cc5b70c961532888c6470d453f3694583ef1d7a3f2608e8f091e7e3d042ac85c91a353af67e4807111523f347eb4a6b9d7a04747528fd31d76172495a815714d53c86131864522213b467688f1b07163c82959c69104c50fbe95a83ef02ae29b2958cf410b923c22957c5b320f54a2e03884ec87df0fbc7534fd380e222a21f7cf43023a3f4c049809900e201bc9458217256a48a437e86ff07dd4a2e7e9807123a53f4e7a188a90dc6458495a81571fa649362ac8a74a2230984131843f0882191c0b7911087df0fb479d8f391fa60fbc2ac8a52a41f14c40684f239bca19421f7c3c3078a3c8a08ec3ef007e4a2c08e91829d3f14ec25f46b5897e1ab4270411d80da0fbc007928b03c20ef40ee8251241e22a401f82c305c61ad49578ebb1d3e3ed40a2811c8d6b483c17183ef01420b0c036800f251607841de924d1152010401f86b525564acc75a46b59d763a7c09f86b4a5174934036920f11524ae41f7524d80da483c45483ef008a003c7e4820d03ba0784246928b20e504760608061065e047275ccebb09ee3ae2907d24d25624aec03683ef001e07840ee848d008a00fc90790730c7a191c2a68d151e7a14ec74a52bba49a0fbc022920f2573027c95a8a671d4e4ade2ac8f3ea56b0514753520f80da483a959c14514cd493603684eca41f13b49078fd09f9b140c7e643ef80da0fbc7a1924d05d63cea926d24d01714ac67e892af8ab23a9a956c0c90a8244fa926c20b1e752286030832f054a228409043ef80da13b47a1924d041a0fbc91b80b4a557465c8ffd1ff242548de7538f3f02ae156491b84f71e7a48b47a2527f8dbe1c5208ec11d11420a8a926cf4300da13b47a08ea723a63cfc2ac8d1b0b8e3d2491b8bf507ca0b2c79c523785860b8c8594eeb9f9e07e4775520f89ee3f32859cea71e7e3ce403186fb065e42cc8cb51ed8dd2134a410c48b07d11ad675d8fb51dd63a7c136832f00c200cc060811f0fda1fbc41082a3054a) (ReplayFast.packedGroup 6 0x9aa0fc3af283d51461808342a89f1d9c3b686d4a89b123434a81d704c9512e36286b90ef1512629485210e0243b2a23c65b01ad511624681c304c1510e34a81c504c5510634a81c504c950fe24681d304c150f632d80d72877435c34d54398c96191c2f9543784b243e687c869a81af116406b823ea7871e4c9e154358e4614d2a19c09502b150c62be86010b35506633d9418a75710ec21b82ad2755507e377829ca49319eca0f434588320ac41764341868a11041a0418f831e49229fec46927f950be15583eca7874f0c3cc54018f1e5002a16c10f04b550ae1559429a5360cfaa13c10f02a550960e4821ea847124c3db54218cde421aa0fc18d2831507607b90c4a83719b434787bb0d4d5066238905aa82f03dc12454158d1a187c35144a389121efc25154138e1a0aeaa08c81b02b1503e244849ea81b05fca05c58702dd502624290b694cf1594533540788c620eaa02c4650f45500e23287c10949128e22f841d09454f8e9f188b2a803072c1f54b4f8aca2d3a9ffc4890f7a128a9fec18d048d4e3e0b8938ea7f7121485a53eb900e22e49f553f98cc61e623a9c7530b154fde3aa9324a6d7117c9b553f58f7e49829f9c07905714fc63758296870b0e14120535f8cd24d7a9f7c43b086e10e4155833f0f4e0fa29f6c0f721a54fae3318796910b198c44253e98eba4dd29f3c68d0d4d4f9634787b8a7c721b42cd53e1856646ea9efc09f02b520ee241883aa7bb115c3ae8796a7b7105424f53d9850e0ddc1d853d788da03d4123817f0316024c05591a1274d4f5633586a2a79f03c49e753d3850e0ec29e8c7030e294f3e0738026a79b0a1c17653cb86ea0ed29e4c6470aa14f1e2a693c58dd213529e1c7e3116d4f063258550a77f03e40ad53bb8cde4eea9dec68f0f761a929ddd05f20b6011c075817f004d4ee61b9937588ae4dd43cb53b78dda134a9dac70905754ece337905aa76301d41a153a988da4ea29d7c58302dd4eb615993ab82520cf2437c80710dd4ea63379354a74f03d41238323063a062c9d153a5863a4e8e375829aa743108404c821ea73f122423087bd09494e7622e939b8cce1e629ccc287272e1e6c18f5397850e0eca9cac46126d54e4e2bf85f0a72303d4862538f8eb60ed29c6c0f5048d4e2e346861f0d494e268888550a70f06541da538580ea009a9a5c6bd26954e0e0358138a6b7055c0ad831d00d60b949ad538181f20c8a9bfc3a90eed4df6348907ca6f711949b5536589224d929b7c46126dd4de60ba823ca6ef45f411e5375a1820e4a9b9c3b926e3111418f536f89121efc252525ba4021c1492d536d8336416a090c45f02414dae24284a48b431684328536986e620e29afc68d26bd4d9e0bd8240a6cb04ac8a453638f7e4d8624490e4a6bf185c352535d8e060aea9adc04301714d6638584eea6af1bbc14b535581ea09329a9c8010ff54d4618e934f85fe1cea9a6c6e70eea4d2e365873aa0cb120c2079064a693013414a534785560cf29a2c4150e394d0e3728296a68319bc868533f8cde093299ec07b09d94cee02d85010df602348bc84e2a57f1b7495f5339840a46e299bc6e5266b010c14c533380ae0504043533183ea4adc409808e848b011c0d3822b048a194283bc07320ed4cbe0a6808ea65b1bec152532ba57e051c8bf532986ae2af2993c7df011d4c960b28380903701d478e45ad8b5a206a932c07324ca0792991c147011d4c8634787b4a63f01dc94745e78bce47d298ec15b14414c6e024815a97c3165c5f04ea780ea3a9a98cc463093d10260f783c3081106ce0d987c6a62f1b1492d5315805a141c8e95313870e09fa97bc6f125ed4c4641284f50fbe022a987c2d30db60e34043930d90260a0a975c04d25d54c2e34a9072a6131b948b650938de201448495307857a424415f530580f20f6415f5303809a1bbc1d7829aa603012c26852ff8de2014426b52fd890642d289fc0c9227d4bee3948306a5f31b2c35d8778a5ef014426a4fb59f6a0a0a8a1c5ab22854bd636e91d2a5e71b7425f82810a6e0c248d852f180a242ca957c04f255d42ce16e90b2a5df1b8c96652ed86160382975c2e70dca4ba61d2829aa5cf01f489252e187124b82972c53725c71b7425f52e18db60a0a74fc6dd1d3d4b7e297872ca5bb0dd41f552db8e020eea7dacfb502f94b6637185170e354b5e045918905494b56372871aa5a71c04288871aa5a31c0c38d52cf80f242ca966c50d09a54b2e38782bca3070e7c8c147e58f8a1f9407049fd841a27f2964c4f71d414b1e29d8bf2a58b0184424899ea58701ac0a780c51e7d4b06035814f041a02d295fc03506160a0295bc03b256b0e1c14152b180ca0f0c15352ab8dde0a6a94bc63d0be549e623390aea4c703e42a75253837e05ba927c06d041602e2926c6e5053148de2429066a463191435147cf90ae1f3c14151d38b2613028c1c315052945be36e828110aa1302859c7030dca424e15f82bd0536424414c4fdf8de20a6a45dc6f10531216645d85c910b13f4e036820b01653f3e0218294959b0fb40f983c315993efe03892589f6b1fdc40b4be587e60fb41e18be49e8f0634234867920b515563e1849b0f71153e2a786410aa906e640e8f3f242600740dc4eeb80763baa79fc6fb00d2207491882a49e7b29f453f85fd14f13c7619d87092201))) (q (q (ReplayFast.packedGroup 6 0x1f6401390db009a0a4425e8da702f62f5a0b9c05d05860b741738df3254e1bec96b8d9681ab00ac0a68dd10e32266c36f864f045e190c1188309061632c43ec87d721b645a40b991f5225615349138e3105860b9c703805d01a938c6118822f225638545a68e0d17c20a5c71851f58c9e1924321864d1e46378402e90d905c216bc9118db3111237ba86cc05d1ac247d20b9ccb10fae45a43ec830b061200ac0a68dd10e32266c36f82d721b205cc06a8deb244e459435891f59bbe4a9c37d92d71b251ac625986fd045e08c413a8027098e1c5206ac4ad21b60c24015864f045e08ac32486430c9a08c4895854d244e385425f86ad0d621b648bd8e310ab2507c88f8daf25ae37f416e80d482e70c2c184864f045e190c1188de5225615349138e2081ab2c3406a8172a1b30b5c0a687191336193c11786430462017402d8df71bca44ac16e854d263932c61858309029a1c644cd8cb100ba016c02c8df71bca36ec16e946f0b5e01347038dab05ae07d40474cb1805605341af808a969b37ac70692eb1b5d266e327822f0456190c118822d1b06359c70f802b029a13fc256805d21b232c41858de904e644ac2a685231c262d344cd899d01aa009c0268dad02e61f640458089059a0b5c0f381e91bf652047054173a1b61f1c0b984bc9963360c6b38e1f029a436402e84ff0056193c117822b0c8608c48fa8de904e644ac2a685231c262d34620899d004e01341488dad196205d40bd808925a71e0c25e51f5a1b2017427f802b046208b4169808b265638ac3ec86ad0fce52346ce92d702720cec6fd50d980ba13fc015822f046214ec709912b1bd20b4c99586ad0abe45ea38cc7191b9d22a628294cb29611c6638c8dd1089210f436f88a90e423ae416e831d0e7e48948b24a7185c23ae2454cdd10dbe1c64324864d224a29c417090d925a6488c2f99449115129c69378a709b0f14242828e1094e338cc6b491150a22193c32191250a9a08c411784b50e3209d401380291ba219345388d7b1afa360416b94650fb2436c8fa8d870f3652749a6819d0b6d29c66b491150a224494118822f096a1c6413a80271c2a38a429d80291c1a0b5ca3287d921b63a7c7758deb009a36ba38cd4a914e23564a4387011ba21b7c25a864f045e190c3268231299e1c84a6982732256009c2a68d63009a1c6439f853b1ab614441448d650b6e524aa69cdd1290e533c39086df0c9e112421e8643063a4894a68c54d0e7d533e5388d68a95329c4a438dd1242b0b0c75c8d6894e33744a4386df0c9e08bc321864d0462053490a82c3059a0b5c6b08d791be644ac97592d30a9a37d42db8da51bf214ec2c9815b14e14856a438dd10dbe12d43278449045e10f43218231242a52a42a694cf1b094856a43926f24291c666e886df089208bc21e82310e421cfc38c831d051209cc0135215829a521c6e886df096a193c224822f087a190c11894a90a9a4854a67c7210e7e0c7413994cd804e0a2475c5215805612d41178231299209cc013804d242a016c04587d921b638546d7853b1dd6485c7145215a99208c411784b504e6009c026802b0e0237d46d2853b299a1f6486d8eeb242a37e2a66c08f184a07dc6da91e71bf1532601594c91bea377c95f94cb90aa3a7aa64c02b00b6022c3ec911b1bd64afc70a54c79bea377c29d830b188152a6892948789b21124117843d0462360c6b38dfb0056051c166805b1c5652a4709912b063a37a4178830b142e0554a43932b0d5a4b5aa54c05b059a051c015853b0a0a022c3ec87d721b6207425f86ad11260a94a548d9ca98b0b5c7055481a90236faa61c6ff0f7151c619f9470a98300ac0188d7ca9731c0ca5c54bda97a52fe1ab834d145943d687a873ca97b28ac1b18a3aa9770b4c16b8de0a9730b8438b54b78e0652b2a5ac02f005635daa59c6df22c152c616992bea83f0134a0f54af85861c5aa56c2dd0e2d52ae09c8150a9530ca4a38549fa93e36e2a53c4c7004d529602e84e2a94708bc115804d0341519601881fb26465192a50c72123193ade117822b0c8619340d08eb7033d527e117822d0bbe0772a4ec79b089210f48fc877729370a4418e549780ba0b54a4b5499859e525e0fd808ca46708bc1189232a92b11242218231045a1bf4381833f0271524e2c98bfca9231b8c28b92d0a91f052c29d8a30984b01640f48086955b10f41158447163a312c5dd817b155a309420f83b0955b2ab458e548d818204f4070548b80ba08c41168139067635e4a44c2cd0df64b5aa43c4f5263e387aa42c4bf29071e0c045548187b24792a3fc22f045a079c0fa81e91bc236cc1ec81daa8fb1a14a1b547b809e368aa3cc139223d2ab60bb8aaca8ef1c0c15e5475a8e60cbc6fe54738c9e1924321864d223d51c6118822d027151be117823128dd4b5e118822d02724324194813b25ad51be14c82730d7e009aa36c44f129b11ec24c494b845e08c44a5894d004d51aea34851b1ac351ac16282d31ac151ae6ef82cd1abd51a66f482c51bf5519e287850d05e15196118822d011e4ccc09d81311add518e0d78254a2b719cc235915aa8c31c3c03e9092852f0e9c14b545f81ba08faa2ec4b9096a17c2418c477079212644188844a8b71c9c328545984ee09d419e54578cea033432854558cb64de2a29d0c5008e50620eac1cf03aa) (ReplayFast.packedGroup 6 0xb140a2832f096a08bc11888a92466009c8878931015e231a454c64f0c8601142a688a9147e290450c855b015228f2454c0a301422f245e2855b178d1bd643180d5089208bc221823111521bd419e892d1af235bc6bb82c5028a15641978bc912ca29040508026925b110c22486f5067a193c454843d10c60c7406a864312a2254c2a6892d0a76252c4cd830b1882028ca47499b8296377c94e8d930df61564060832f2495252e1178231004e252c4cd89a892a7110c224833d12a2052c1178231008a48cc01386cf12a61d2ca3a49c58ab236424cdc30b0ab2364a4a9c8c712c202bca35893092a308bc11884f7125a011491980270d9e1d2ca3a894112ca0c2c760492d9bc636646fa830b0ab20cbc60e46f5915210f42248863063a03546e8864f0c8635d446988d7125a153437a84f71c251bd6a34814b04561bd4497894901424b1c6e4494994ca282406e8a2e925f02a40518a011442037450b46f5a8d2052c11782310dea009a496d469029608bc1188045004e24b437ac92f1b860c2c37a80af118924be4a4830b1b8524b621e844709ea13f49e28de91c4e16a42d5830b1c5a36b41dc838d1285235e6e8843d0892218c18e80d50dbe5254913918522c9234e224844328e122a621e844910c60c746e8864f0c8612cc35f86cd29a1218e118822f2256193c321854d04e6035402180270e3235d4118822f04e6010c013912b1b92052c321864d0a7613dc469899d015e24d46e282cb1b9e371c28e92eb0b6e37346d0859313611c6625a8dca8deb08bc118892d125e009a358c2cd0df645ea0b9ce0f00ba156470a8d990e421bf43a5833b291237d206ac0d502e61bd42af86b08deb08bc11894b522565302358c1730e321ac46bf84ff029a035429b8dd113361b7c21e864310c61bd437d86f71b0a35e46c48721291609d43d3873b02aa235c0d4486380ba45ec27082cd05a60b5c4318d791aee35ec3f092eb0b5e02246b881e91ae51ac638c899b01aa14ec35885371ba21b7c224822f087a08c42b68e151c361c84913873b063a1eec1398eb9138a442a358c1730056053406a85370e32266c6e88449045e10f4118912b063a489c2b58deb1c420b4c02e917b0d5a4caa0b9c0d50a6e1c644cd8dd1089208bc21e82311ab214ec6b1912b063a489c6b440d59ba21c644cd864f045e190c11880d502e6357c895854d1ad21bf413986df0d621c8439d84470c9a15946b6879b0f4e1eec3ac89b50da91ac69138231045e09cc4d694cc82e7035438c899b1ba2485421e844904f60c7406a8d590616374438c899b0dbe193c117822b046205cc6ad8d690dfa489c8b286b10966013c38a802722aa24b40d081a71027107c17641739ad210f4224827b063a35641858dd10e32266c36f864f045e08c439086fd244e1cf48b284b30e2a455428b84c71aca009c4a885951ada1e6c6b540d59ba21c644cd86df01aa13d427f91611c4103560a68dd10e32266c36f80d51afe05cc16182cd1b4e35e20b9c05d045e08c40b98d77225653046be808b0fb2436c25f86ad1b0a45ec2ac948b1add05ce02e8dd10dbe112421e827b005e0c7404587d90fae436c8b492e31afa361491386b11af24a9c37d92d71add035638c899b1ba2193c224843d0c8600ac0b9827b11520c7406a854d244e385206ac0d502e60b4c21e844904f60c744a9814d0e3208ac4098b1d1462252c6208155009e13246258aad153e36aa409c4b3087a112413d831d029a08bc1188813004e056c4624813887a112413d831d05a600ac0a687190456013c26384cd145e2c6c6228155153e36ac0bb817b011e204c13f4a9f85a600ac118822d00ba4cac04586ad0fb2446c13f813925ae05ec6d28daf05563c724a9c22f046224b45dd892f1772529c8b2417381aa00ac0a68719133637443278449045e10f432486430c9a08c40b9831d1e46017454f82c305ae3584a5d91f504ea16bc91188631b6617e46f787e10b9a02244a98c4d28fe009ca3d9164953f0174015814d0dbe022c6f587d7244e45a48b286b121b105ce06a802b029a374438c899b0dbe193c1178643046244ac2a68173153e0b0c16e8df700b6022c3ec87e7291a381a54fc231045e44ac139822b169a2eec5f98b0d126a1484013804d052236ac5eb817502f62a7c3138bfc969b0b346d38df682e708c4117912b01aa00ac0a68719133601740b9885b10c6436c3f387e1291a038c045808905860b3416b81e7196212f42c6817729462d32658ce15196236625a6cb4d1b4a3a9c6c6417380ba193c3218231045e44ac2a680d50056053438c899b1ba205cc16b808b0fb21f9ca468df31c0f0b74139822f0462381c91382891372009a6f9c64f0c8615346e8871913361b7c5108155292a1c5a658cea71be905ce02e8231045e44ac0158173196237cc6db8e0d232e138495e8df49c1b156475c8e078c9e112432484430c861934118822d067e51e26f9d2eb00ba215c3f0808b01120b346f981e7045e08b46d281e903ee36d46fc83a103ba38042e086f7294937ce0b98db78dbe369e3818716996301740158cb1059a37cc70687d90112369c42887e91c0d369e0f38231045e44ac702822d097e12f4356858d294a528c2e08da703ba07a46db4e0d8fce381ea468d971d4e3832658c231045e44ac70282730456022c5dd8b0d126a)) (q (ReplayFast.packedGroup 6 0x37446d48de31c2235f40a6927b261e1f5c70a8e17103a1c8436a874f1c321be444992d71b3129c60a68dcf001603540248d831b8a363402580290d6e36745388dab03ee023c3ec90db223635ac70292f51bc135ae00580d50096011c024843d088e0ec432686430b6e00a46e88d6b1bc62f847758ded0a6e37c43cd934c9ad71adc6e88d6b26264b841848e1723f2386a6d5ce111bce38246d2c6dd266135ae36e92b694e319340058dd10c920b842d78a711ad617cc8744d9d801603540238da09b1b002c90b4d7d83ee35f47084d83801649bc6e74d7d83ce07a4a4f4d7784e601240134d758ab245ea6b6c1410115310602d8dc4933715246e449538612042a42ec0d50892110c03a833f00fe08b40ad81348fdf1c2490f47ed92a6192422184470c9a1d643cd87b48fb71bec44947c78652487a35bcdd1058635843e3899b0fb6235c06a807d058635843e387db11ae03544cd80751b3a1fb435b8e2a8fdb156470f47db85a637a23e3c5751ab91ade3908d610586111c326899b0e12531498282d31c3e36746df8de9095a01740a086eb11ae03546c1801b001600ac060918d05360a641d283a7061236b43ac81e902be4a0c194811f0fda1fbc3f387c710ba1f6ca4686b71882022429b8e1309ea44726b0cd610dfe35b26b0cd6d0dfa358246bc04911ad35b636f94ae9ad7112422192832762488a578caf11c1526a602789a89acb1e3c1f84d63808e054a578cd6705aa37a24b2c2050165235e3758319053115d65788dc500de15d416180d512ca235a578c5750596371a517d0c9125f053c06a45758aea28bc1618dcf125e029c9198ed0925f2bc404f9233125d2bc657880b68aeb28bc161809b1b9e1b7c75c85751ac3110c32487b8945f0b0c5178d6100da36fc75c8dc09ac328bc161822f045a035401f80b9246625946b18db103ba076c1ee8d609ac70b0ca3493051b7d259618c89649ac3192432685150a3a17ba517ca2f1ab7002c578c03f01a91bd611782310de929be11782310d9a1b3c0134a2f94de0b0c5178d5b00d601bc038946915e2357e28e871c95e306ac324864d15e1356e5178a6f03560b0c324864d017202cc06a814f1ab651a428a851d15e317c475b8af1058a000a6add2330586112422182bd06863ae46e74a2f94de0b0c51780b9129609d4a354a2f8dd206ac16184490c92110c326806b00de01c419e946b28d23ae42ba85f900060b14a3a8d951bee380451785cd191929be16186eb14de0a626acc7050e9532c628d871c94df0c6406a806b00e2110c224806f067a04f41618dcf1d7232c4a3a809714de2902658c449087a4d6c05d4af18c9a190c2db8649035617c46fc8df71bea36942e4859303da2bc2626c78324f5312e36d838d1f693116166832f03de0f0c99991890545310627d84e0983b08bc118827500fa009a5fec6dd007a45fc1404bf38e021c5a5ebc2c901152f26314861f09d52f1e919910e977715646e54b4d865e28fa58ec00b02712c6e03a8138961b11743cc4aada29e2a7e835849894df51cc517c5591c41288603e92ca9413181c0d78dbc935b15645e449a9845e08ac902499b859a37ea4c5c22d141a193c22486490886190c32683431446286408d911e92a71e9c0d448b1916205f244cc5011131051e0f885c9267504f606a8d75027a051c6c8806b1ab9252601e86dd12924afa49ac49f29790b6e70982db1c3d1bd635f86c1004d0b6e27c8e2681ab193c32180d50dea09d44a5854d089208bc21e82311aea24d416182e305b60c744a984b5004e02847098de90616523a4a9ce131bd2387c4a8c53b006e0c2c36e828109ee252642a84be926b374437a864f0c86035413a894b0a9a24d475c8ea71aea052c224822f087a08c4709853b129212d40138043063a37a41858c4e929336744a58e13045e08c470f84f70ab226b468a8a6f0146009a49ac9491b06035437a893505b6254432780d50dea190c13a894b0a9a252449a843d08920b6c18e89531ba226a44cd495384ea08bc11884b50e1e009c054910e926b035437a827512963744117823112a61bac021829b2466009c15f9065126a372429d8d74926b193c321854d126a0da44c5495381aa1bd44a489530c9e190c13a894b0a9a3744224843d063a266c504870f1b063854a4780a3221d282632786430a9a26a66c28e150a76523c0518c4109ee387a4cdc22f0462009c35f86cd0e7d254e184895312cb010ca3749539b0625461858dea92931bd438180d505c63b446e8492f8dbe1c6a46bcdc305a2371a37ac6f511a6235c6e7492d8c9e1924321864d1afe0c2c79148d791ae1bd62248dd108860cf437a94750e3222a66ce832f1bf5218e6ef832f1b251c66390921c8deb24b42218449067a1bd421e8863063a035411587190d922504482830b01ba37944b1887b22c91c66496814b0886112419e86f5087a218c18e80d5045e08c44a5892f0e3213d401388a928d225241858de8929328ac0508bb49153193c32486430c9a22a488a8948929708bc11884b3008a009a497c92d0296110c224833d0dea10f4431831d01aa193c117822b0c92190c32682310a9a1c64013892f28d2252c28a8949929237da4a5d4690c9e1924321864d222a531c4a4c2c51e4524be497894901422f12496c44308920cf437a886301aa35fc6bc8d6f1aee) (q (ReplayFast.packedGroup 6 0x3744324864d00e201bc04e809b00d601b42f88893027a469c4a98549126e000a449c44308920cf41168a1913e2283451281af12690b6e35b817305b6035409e844300de1124035833d125a224c45449359b6a0cbc6c7492d80e21924326806d0be208b451e8a191486283c04c8a0913e5224e16d80d500e21924326817300da17c4221806f089201ac19e813d0d6e3744a59947511260ba450c489381aa01c4035844300de112419e813d28ea262c51e8a431482136c49642db9ab605cc6e886490c9a254c9168935246601c4037806b00da17c4001893705b61bf44494937846208ac0818309234e14dc35b88d3126d24d649a8dce938b469c6e882310456040c184853712a605cc35b82db1bd2384c469c6dd11a524d66e88d5b234e08c411581030e6e1c5225ec6dd007a24d20b9c4bd02e601c42898d5b178d268607c873a933708bc11889a11346009a0b9c1731b9d254e11582310632040a49bce0f1bea3a846cc48d3807a234a49acbe1071a1f3a468c937138a372a0b9c02902e614746ae41739ba21b7c9e88dd10dbe458435b844908860cfc0b984bd00d651d44a9893511a2262e09e8449087a28ac50c82e9063924d609e843d08860c2438e809505d624d24a9cdd102e612f4916806b1125234604a871c91271adc32786490c8619346fe8e151c424b2488f485d828a36623f6c1451b2512f60148d5c836700f436e828082e700a406a8173007e35a20b9cdd10dbe48cc38a40299ba2373c01484f5296600a40b984ff1c4105ce01484f51ba2373c380927e805300a40b98dca805306cc0148dcf0d6e374425a8c1d245e12f442e90c9027631046e484b5183a08c4117802704e61fb4115803101161f6486d92d70d5a12fc29b810b0612360a3f6c7ed1be9217625a8029183a217402d80571b29217622184b500523074224833d046208bc25e802704e629bc0d98dcf1ba248bc38086b70e9621723f6c22b0462377c3f6889317f912f60d98dcf1ba248bc25a8029183a1adc224822b088608c402a8077029a0cf4468947510ba0c6408585371c2a00c404587d90fae436c40e84bd097e254c2c686ad23f20a947014953806212fc35686d9054a37fa468c701243d21760a6822b046237ac70a802f17fa022c18487d90216436c97247ed9bbe37d4017948325c506ce0148dd11b9e1b7c35b80d5027a006c3f6885d183a4b340d99191244e53246c2485d82e603543f68019003637446e786df1c421c8437e885c83671adc01480d5027a1fb402a801b1ba2373c36f807f0892110c60e807b00ee4b3419e81552982022c3ec898b036635e46b98d6f188a35ea0d9c44708860f9c11689531bea36d46ca84ab0a7603044688a11036629424a9c9f712a636e44cd8d8e931704f435b8dd105ce3ae44c549f79c0a365c4cdc53b1699254e221844707e60f0c62283e71b3214ec52847eda2ca373c3f6922502e6373c6e88889a96638823f6d16501aa015409e81731b9e1adc6e8850d1afe00ac04587d7103a38844a9807500e637dc6dd8e250f4e486471141739b9e1adc02e8173005600b43f6813d298252d46b8921125d636046bd81fb011e1f5c8b4920d1b1236143d38d8a8fdb05cc01787ed1b85217639d88890da91fb66e8802902e600c411582310632266c08541739ba621746e88dcf0dbe1adc39086fd02e61cec39e85370a920c2418c80f90fda37442a486fd0e42017435b874b065227dc19d814d1afa2ff41568d990ab2288a4fbcdd10a921adc0a6805d01162ff43eb8df5103a4cb23f6c05d1bc6053404587d90fae436c40e84bf0d5a45ec2ac874b1b260ca419d932d1bbd05ce6e786fd1ba21c8442e805d00521b7c35b84490456110c11887ed14e204ec04587d90fae436c40e874b06524cb46b5833d231a361c08594b70a6e05cc97184bf1b261ab46ba417389661adc6e886df0e421bf44fb84d902e645ec37b8e190f4e386a6c3c4b300ba1adc6e8802910ba29c409d8309063237246c1cbfd1b8535f602e86b701161f6488d84d91ba20a045fe86ad02e645ea6b5c33b1b8929c61158231020a1ce408149f7803646623f6c6fd0e421b4436987ec91131c843f6485d81aa37446e7885d12a601cc03a86fd0e42017435b813d01161f5c8b4881d0e960ca49968db5111238043d38e0292a71bf43908449088627dc75c86fd0e42458c06a485d80ba1adc09e808b0fae20746e88dcf0dbe21744a9870314e21ab46c2932b295a37aa538c64f0c92190c326917b0ab2447a4a9cdfd28ea4cb2469c4bf10aa0a02449c53712a500a66e98dcf00521c0c00580d50026374436f872111a64632014c0290016035400880131ba2373c36f8d6b1bf900a6449800b01aa00440098dd11b9e1b7c35b8a71005235ae39086fd0daa234e6b587210022004c3f6c43d0c861fb2014c29f0052002c4698d9f00b6050404587d722d24a9c7104a7180160354025850509fe383a449c00b01aa373c538921700b61c040248047009600a4008800b0026374436f86b71b0e224c6be8da3029a022c5fe87d90612436c9718537244e36ba6bec04b1b0e016c02480290d6e37446c187d921b605346be9315097e379c714853717fa0c249134d7d8092374436e8d7d1bd5360e0a6808a9afb004400986df087a190c39086d50fda35ae39d80ff0e79224e6c3805b0d6e) (ReplayFast.packedGroup 6 0xafa911c49324454afe2338e2502020e9418e52bd8922423a95bc0fb0639426e300909aa53b075c1f543cb835a0f2a94ccd270c1a35326e1c6751b854a56a0990e7057201e42fa527f88ee0ff424c4e21a11a41fc0b88e20847305c411c527ba4f6101c1fe8be6a4f72b3c1fd8aa294971a5c24a8a4aa4df0ddc0b183b0a4d31e3c3dc524b95f6101c609423981a608e2192c467064a0ec2922c287064148be3a4913ca4471d243a38e2aa43b0d9462f521ba13a06a290bc4930e920cfc3868dc4a42b1dbc6e55205841e09928fbc1c909ce17d28fac2791c6147669fc8c00a3ab42ec49651d3915e4e6a8e1c63d279146ce3299086a34f0bfc225519983824a62712c1011c4946460dd93aea31b08bc1bb908ea2df199c22e916f04794626310821ea30b17ec10f4ec1825e3b028c1c7c312a545fe3c783ea9b7704442408dbaa2df42ec83f5165a0e603146fa51638d2e41f233ec67d0ca144ae6a886011a99447e3b983b4a1d306140cb8026a1b333b41fe8afa9bcb19c46f2509788d246ca5bfc47908f62dfa7dac721063d3c8e2988df49497225c03a8a4a9e431ae49224f1d888a10ec224811c95ef2bdc0db8a909dd7111421d83b29d8304b40134eb78302009a675c265213e07825c7cacf19d606bc5c74e9f86f21d62718c377004d38b639b8293063d38ae233908f21620de436a4e298ce2130c6d685b49c4f42ec3cc4e258cf2093a711c8d7077138863ad83b89b7f1e346df4e1f830a009a70ecdeb0016011487685269c370cfc70683429c3314bc29883069c2f124c3c68787023938560258528823b42c408e844a9c2711ec23b8b8e9c2301249264e0f809246fa706c075057d382e126905b008e46c2704c3551931381e2258397063938161bc844a9c0706dc1294e018d7a1ae43c84dff864a0ee26e4c4671b9137f603c88969bf7300406c8b129bf3020457d4df7953e45426fac26520e601cc0994df38096135a6f8c01d03c137be6ac89529bdb0db46874deb8a524a5428f4de980de0ae26f3c2fb08ce00a484b831c9bcb130c2a54de381960c1a6f0c1131bbf1a2c12c4dd385220c826e5c4c30c4e16ea6e4c31f1b8f0e5c2254dc58d2e12543dc4dc38336093a6e0c7490da936fe3c386d4948719d45214dbd85fe4b7a6ddc68904b136e623d82589b6b1d1c96f4db3891a112a6b9c4691ae536be0db868904ad36b6325854a9b57119c0cd8101049d36a6180896081af199c06b4da3898a1bca6cfc84b0cce42ec06b4325888a0c92660c37519813676234905a9b370bec18f4d9994124f5a6cbc039261d2d3654e8b4c988b016c6224d958456515a6c9c05b29313646280949688130b3c2044d8f85ba4b3a451c05b11451d160068744912701f444941738db605ca6c6c48f28010d1604c83449b1704a4a194d898d12518a612c02d1849361e22a93789b0b119c9cb499f80724c4a01ac0351d3d0f4e01e916e845300ec8e9422782d20f4a030c061133d05861138160818708a40614a6f88b229ba496c45d1259360e01e92e29b0301a499642978dde0a5a6bfc65f27b935f623293fe9af7141c90d4be180762f826bcc06d267135de23693549ae719d49b64d718cda4ef26b7c049230535ae25a91d89ad3121c8a4428584560a126adc463049522a637588a88b671bb42d94c1d896a307245dc051117531061749336978f146c7904bbb80a2470a5a6c697021a254c83e87050f212a76243944094e3124c3a482af217d29be332945e94a3199424c90a528bd290e82d824d018a061a51ec2b100d60bc2517c45d0cce2004457823d271e41fa512c65f02ee117411e4a11855646ea507c68f23a9036633280d8941b11b49dd4a0981ea4ff24fbc0f7031d27c63e1810c938b1a0432d869a8ba3174412b49ad8882266e21b831e916311a412540c1818200cc458498b8d1206bc12b496189164d1a4a9c697092a1ed249bc1c3091a0f9a49ac33f068603149c2492f88ce4dc41d9492d8cce08fa469c04f23824f12468c6790499232639c84a881b3036411f48c1892a0982454c04906320a721e7c53f0a8a19421e6c3cf08620f32449c70f21da1a54160c2c104c916ce02785b29113146c9344863807a1b74260485d80da058c10281e08fdb08bc1188d7685b71b9c8fb4173871a0a0a04ec073027100a6014809d1ab9035621082ec813b027406a813d80d624ba06ac443089237440b9809d027a0354037833d012a01c435b82db1c3a366c6fc832f13590b6e6e88173027a035403884f51ba213f44448e1e81ab13d46ad80d5246648b48878dc91b9a13e46e5413d813a356c0b986b7045e08c409e82db1b221fb401384b51776266a3f6cd91088609d4a2c8961065e371216dcd5b045e08c405782db004e12d446842db888609d4a2c89311b8a0cbc6c8413d88921924221864d045a01c404b806f00da0254049833d0be22f1454e8934813b356c35b8dd1045e08ac11882db09ea027406a91a70206254c29b854906121fb413a8027096a271451782e3027a23023f6c09d01aa08b48d1809d01aa356c6e8895305b613d48d38549046208ac08183090a6e1adc224822f08860cf409e87ed10c6231c46480268fdb1adc16d84f51ba2356c04e80d5234e14dc2a482310456040c184893711a61454709413d90ba234c3f6409d85b613d46ad81730d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x2842a83c417017938962368e24a99b06b4a665505a3a602caa81c07921fd53960ba94e4a6af1a548f84553a6ae4fc48e78bbb2692154a3cfd35727e21e7a74bce97239e3ceaa80c0fd049153fe22887989e47191c79143cb86e60fe41e5439387f20e4aa7ec00d003a0692464c46f119153de237844aa16f0db485b54e7863a1c84375873aa43b007400b8132a16f343c90e939f216d534e24494d2a16f487485b8c1316d653646ab949d20d22ebc676847f29ed536624494d8a16f48746098461216e2dac00d94e719994da633886510a8216f223ec47d26d143368668d86a9f70a2c39b832081b3117406c54f98eae161c1c054f79bc23512a68cd0f29a233b2a7ac37d07d153ce1b98390a9e30aaca77c48b217d53b62c4875890630dcc1fa8830a9d70dfc22554e9803a003c08253758eba197c0bc9374a9cf355c57d908d82ea42329edc48327b553960bc8b60a9c752cc85d8d7ea9c3100c8528d86a9bf09cc13a82eea9bb0a2407f8320a9b700fc08250b7890e42daa6cc46127b5535e1bd83eaa11b11543338e272119535624394d388c21292a68c3f51999533e28086fb0ff136260898d88a4d3123c934532b891a4caaa2cc44528b1533623f882f20d20f2412994cb853e043c19e539ba736200a1c5c45d071528461bd8a10a993112c715c3371c55531e20a80bca5cb04344a9905d1ab143d637390f4926f51140e192e5126d530637594c0a98b0bec857831f0092530e372829aa983010c14d54bb8dc21c5c3628774a96f1b94190438b900222bc846838b20fd52d63818e0ca9671154330817b047952c6333817b27d152be42194a988ee1262a53c8af0f31528e45c879881b3036485d93f89b5f11fc6d7549f8d721dd2a4ec45d0cce22b43cc5499a8264ed43dc5497900208f2a4ac0511fbd0e3e401882d071d524e3708774a91f523c651840119ad523e1fb83fb1959520e45b87d31b0d4bd6007801701651d8e333845d25ea24b23afc6470a991abe3b186af0ebd4b2e20e8d7c9b831d1c6e04107a9064b2c083548d80160682a45c04105d952262c08650a90f0d0c19f80752345520e00a800b020d4f26235876f0ce61e92878c4cd033a43c22a9c6710aa6192c2de53859052010c1d84d8389ea360a00dc01b1bd94a6694c8afa80374e1420d801b2791436686c8d0ea70b4e146f654818d8a1c5a9c2d38528ff117c8cd547b8e823e9aa3cc4e50a4d483e18080ed241d51d637286e1076d2eae0d881ad175551ce36586c30f2151c630c857f28df130c878546b8dce1cf2a34d4230f661a4c3868790a8b31e9ca2c546584ee09d419f54638d261ee2414c3b127320a62186c8290619517e1578340a8b30cd41f454578afe186433884c30b6950ce36f871728031b0c39e53ff83a6073401353e1a77a01e419e53dd88fe37829ebc04700920eda9e4c36b06ca2ef29dec343067a4bee38482bea25319c48944e2b81964bea254c67709521cbc715517f892a075c8bf53bb8b0e194284bc76f212d4ec6406939b8ffa07fa70fcd7308d208ac33c8f47050a1d1470f8d9c936726cc4da8026a7330ec437783b49b670dd46d95397a0d2362270cce1908954e3e02081a0a70b0d6464c537980e6076a9b8c06b01654db634a8268a6b7422483f529d86ea4a729aac48720e54d4e338854aa6571a540eb82688f931f24046531d890e42d297ac80726b54b9698e83ea856f4bd415b8e4aa57f1bf4a6150a5a14a12622e8c6890ba149ee9a98202a437198490d493ba4f624ec5f7524b8cc2113c90dc1770479474e035806f0679006e00d8deca193071c9f04e2b92a6043434b8705243537ee9258d0e8037119c00d8dfb0836127c20d8467087e11049cc80bc9bf70dac6094df988ce0e5c9aa4d67802600940d0493ba5ca33b206cc45d01b10ade1668fea80370db400d84891a1d008622e908c803737b49b6932b05f6006c95f91b6803724ec9b68021265604ec00d8709056e43cc8d18de680374cac09d936d081e106c01082fb057e386c00d8dfb22da373c911493ba65600849b6841b081e107417d813b1826359c15b8703127637e4729493b88ce4cdc49d4d67a60a3834130412fa98a359a010d36d083604bc99582fb067a42fc233813b0e8e1d24010801b219238ac14991671da20c7a715d0bf22da373c71550c98ad230226fdc00b002a119c149831f063a1cdc082402185f6119c09890c92346008418e8293244504be833812e9b9311748e9493ba93602ca097d36d26560bec19e812d025e08b485f8d5708ce485c8c6908f216237241cb8ed122ce24ec6fd9339004d4db694f932a9c5b0dd41f34dfb85f6119c49d8b13244638b46fd532b86da4cac6874e2188ba3882971c0d325c54d6e45c8796a6ab0c44225534d858a391a9a3c26500e641ca99cc467032e03ec123533181664cdc0208246a6573264995841b26614cde01f80b2a66745b4a618716a6630d44609532d888a0c72995c36d08ce127c6874dab8cea36aa98ec70d00ea0af2989c58b0ca14c3e98782d5059e3ce2987ce49058e391a97acf51059e394a8ecc6ff0f221af438b4dfb88ba08cc6fd90bb23b10e761ce844aa5cb0ffc57d510380d6440a971c7d312594b5e2338291032e0ec2967c06d03c124be149892ea59b4ed4a0987b2a597003c0f052c986860cf438492c780de) (ReplayFast.packedGroup 6 0x4e728eac801115e00842cb907e897312cc25c866923aa16dcae5c75b2b4f05c48b751d5896612e4ad3509d8d1e427225bc4b70966153470ac0d317b347549ce4763896e12cc25c86710b6a15343ad80d30ec52c4601f8e1487a30f541e84b0b82f205d45884a9797b22c2c0bb8a96ab93016401781ef05aa0232ae3c20b259d57163b79386ab83116c32c8798a76f118c52149498a762522786d5c11f15172e9db8f0d0b963e1a9dbc5c90b8e3c5a7bbcf771db216447724f778b2a164c7bb45b98b6e4edc2dc4d158ada159468a55c3a23a03e445d55c189fa3dfaadfc6690d4556f61688f6091471bec27f814d1145566e336959aa8c3014460e9460a14f1174853939cab77085c05c496580da259242cc1f310b156e602e802d03ea0232974c04d25d10ebe1d788a8ab6f22a40ad55b582c608240f055b380f6177c28584eca4e300ac938533d8bbe4cf2309c1f90c25566e232959aab631bb483842c187b20b02ad7c463048d56b637e870905e14956380871a9ac701046b14dc782ee4e6c90d489b8916371a448c1770042435cad448358d22121c132483388ce423c8d3874a8d6701b4020925488170f0c20588330d66207444846b3906a20cc44d881d0d6500160028086ab5703dc2a752b180d602d25ebc02f17ad465602d82cd01151d8637d91948d671d8435992b09e9b3cec7a682c91c9509ae01e826aab5317f44e255a78cd216d2ad2c64b0c8216d2ad1c6450d41568633885b4857b01bc15e46158b221852a46c01729194dde333845d26ed567e07c8320ab3b06b423f8fb6ab371f043d050718cd2185c8385599804245f412b55979b0e45f44c5538786ea104c9c3483b88c220eaacac4910d2e2dbc13281bb1d81564e38084eaa5bf1cbc96f55918e661dac3d254ed8f7a454a9f1cd7f0eba4f8aa32c07528ed48560ca92149b2300bc6c8474584561d1261fc44f187d380e23f8e02942310645085191830646426dac3031b6905ce01c8172a8ab1154a2a437f86fe53b20dcc07303714bce01e92f2926b519449a53c388a24f0a9d3c46d274d2f960d58be49e1301cc784558f8992346c0135583889e560aa75c22f29d524be370892eab17562c08552678c1e499aac6c45b0f2d562e00e81a0ab13116411f558788ea112a61fc459187d561600a800b0215560e852823ea4a70604929558190022892a92c6ed09ad04460889524aaff42ec442557d88f6262aabdc079237155e61ba81e4aaef01ec2785575802a002c0814df38a9237ca71cc145029a38e2ab9c3050e59400680084fb200555c6aae8e7eaadf192c32085b8aadb116411e556b88d61e92ab4c43f086e0ecaab3c3792349556e139955aaacb148c25984c50da930fe22e8c3eaac7003c1bb81891051370e2348dc29a37160c68d476986f21da26d9c22d1b65294622c8a50aac343a482d555f889e08faaaed01b09f640aaaadc277063d494e2c39252aab31b8437283b2aaaf1b8c26a4d098cb219546844dff80a237faaaacba90bfa2eb2aa9c46b289e1e922a5c6770a95554623491f5076a0ecc13990e8aa9f06ac7db553f84e654faaa6c28d00a5552e0798026aa930dd41f3c48f07cd346e1bb8d1aaa8f1bac99a525386ee494a88fc1df02dd1da63b491a48b4f447c302860f1a4916862d385a0aa8b371424a926d04c92d9632c865b0caa2d92aa1ccfb187a29bc5a45541815e056275bc0471d6d54fe13a82ecaa7b123c3dc537388ce4dcaa9dc6e9099d37ce3748df2aa7310fc21b83b8aa4f0ddc1dc54f580820ee287ccb972a4e2dd27e0c48f0f0e53d2748c19100a538d621b83b0827f3a4409f81431c693a4674881491c713ede34290f904ad371e6df87b8873f0e7c6e34ec386ea3b0a733c21b074a087a72fce5f1f6e0b1c16a8e669f6f3fac1648e6e9cbf3f047db82cf1cbd54de7eb8e7f05923fcaa9acaa50c1e2fea6ffc4670096013c6ff553394322be42fe8af48297052c0a68e34aa63111421d83b8a86f50dc686552f89e21b142c54a318c16183c6904a17947e0d245184347942e0d1aa96c469045638c68588e3108952ede0388158976b0cbc7aa43518d323cf21a3cbb506a20d1c5db4bb598322f0c1ae8a3a942f2ed450b552b8d8a1ae43b948d181ee2342a94c68504b1549e1fd8b90aa4b1204a3e55238d0a09521a3c34706962872a1bc5fd1a0d4e66342847b286d286e20383fd1435447e57c860315c537c61da874f14574e6488f4a198c0a182c6a54a17942e28ac1ad8a18976b0d841aa8367176928b600a8df0942f0d241a78a1686a30d441a38a2caa4319d46bb551fa96645f46d742538902089412944a9892a12a2a8ec0ab02b1546e240898aa9070c8c02693a2a7e301e42f8536191764fc48e7854e8ce719cc3b287a0871f05ec1c794b2866320244c54253a0d220bc41c825306620f229a4c6672906212a85bd1cf2692091a5c7d0b71bd92bde57b8b8ea16f4d8485b55198dbe430a5d5c3e108952bde5d58af6a91f523c5f38bdb07ea2fba95bc289256d545e07d818b048d54361ee842687c30f84a865515801a002c0985513808602caa88c6930f6d543e17782ed01621c52254c22d216212a2a11c693284554360b48754aa17107c14680a505d91d563aa8380a16f0dac85b536788aa19849b355098446089458255018cf2062ca804a11837a)) (q (ReplayFast.packedGroup 6 0x584e34987b0ac231a448a4801304c9583e23d93b1a762095a84ac801115e008484a8796ac1b1a3c33687b503521eda2cdc66102f6166a3c1c5050f0552961ec8de8a32b0c4418b844aa2f31beca5291792329227e970874d1022227c3c0560b814e026c01344c1806e1302a42c0310a0a016ca425609818a011c0095607a0e6514e21b824c9adb22ecaa3854e8f4719b4348847120b64cfca29914904ca031400941a98e0a1e8c39081a893370bec4cd90be80af015c6b6560580ee13b2b01c7210e0e1b520a1ceb10286396ab00c6550d35030601080c1125957fe24a909eabfb19ac35355fb837a071caa555f99d861e42afbc723265f032429a507789fe4cba009c01320ed4ede00993b69137004c44d559580265652ac7c0132b1d55860099560aaa3004caa855538026554a8fac01323e938c60098e30aa5b004ca964673802619ca75bc0131d6d43a600990e8a7ff004c9ff5199802646626e0c0131b81387e0098e1e9d83004c76052238026488a08ec01302393c760098f1c9b7f004c6df4e178026385a521c013148524d600989348fdb004c3f654a180265282506c0131419075600981d4a1ef004c87b544f8026513a0c3c013030d4f3e00993ce9b33004c6cc4f0980263c228d0c01323411d9600987649103004c44041a9802606a236ac0130da9009e009802690f701c443d4d75828635d298ac5ab0c5d27b602189ec989b313498a55f5abea393c27c8e4cabeb141c2808f6cabe74f142a884d0abe316ac89852c1807e4b02af7c57d27c7197c9f155ed808a134202cc02f00b20232af5c3f529514d669ac85f0a99f07eca6755e9808201b40b181e125420692af3c6df0e792e0e5d08b0317062e76a718b9ca4e31c0c17192c68f0700d43c1927097af016c5eb55bb85be56eaaf2d0fd08224722af1c167213e10dc82d55e1880641aaaefc57f0c2e16d2885c01306460c7c062910aabbb0bec24595db8052112aaecc0292121575e2449462abab111421d83b09fbf014445d92791fbd552e00980e92a95462e00980ef23152c2e5528bdd08062fc254bcb0b152d4b4e01892d30115478e00791e29a2b15cc68a53d380263f046e049e59ca60b347a849c9831a4f4a009c9c9002615944f255d38b9a3df275fcebf1119517622684030931451634a84b4a13b1a3c3d8509b8d2617ba120c45d04813fae39d83209f871a5c4d14973890625ca6b3c40f226526d624290be934f03d418e49a38f7a45124cec7bd22b525e622c921a92e7103c96e490f921e3f0c16b8e60921f0b441698e708f9b1f3416882c51fd5242e24487b291df03e42a648d9a8ba1cea43ac65f0afa05e49f146cd90ea426a363c43f21691afe31e85f88943117c25044b5825626d2259c53b1d35004e4bc95d30026243c485401391b21afc259862312f2359ca0d86cd00263b82259c8d90d7e25e425a84b30d8e15ac84e88ef1ace3b6427b8eda8d8f26742af89a28d7f1b1c35f86290e2a25cc4d3509d8d8e1afc33487151b9e4272366c6cd0d7e1cecae9c66b0052427248bc4212631237e3de88c891b3245c4f286c70d7e12d425988d90a42147c38b80af11bd438624487bd21c157460958b6ea0d755f4835894ca4f7486c0bb927aa297452c24c55cf891e1a5c132895307ba02f2800c4812b2d237e4e4856711bd21be174871a8b3752cc437859a9cdf400473754c987025322ad4c0f71b8555fe7bb8edca82f19e407b824e8943103c250527f85a63c6a1dac45f07693eee24a94409cc719e4a0b44fb89f6394a4eccfbb059a398a4d8c0ad04410ed61ba840f07692406228927e91df26c40bb88ee8027004c4ec8177120155761dc821507654c3e16f82be9e9b4c3c7a649ed85d20a6a48bcd7112f2245c4f6545da0c21cf24bcc22b12f14c2e2e58f0ea3ab0b147f951758d1a17c246cc8d9134d405e34985f094df121c98549df890a45d24e9c63d20b52736aae85010a0e405a4e1c6930ca126f627c8e7493733dbc7be84fb1ca1245e0098916936b1244839490f8abe243a4bcc66f213923ee34f865091b312d446c8f0c8027004c47d8973896a12cc7b884f71efd23ee00988d989ea1b1c35f871490db573401046d186ea119c9e944b78d1211ec12b4025aafe29ba009c9a7096e004c01286d113ca188c4e946d18026009436885fb08ba199c4f289df0c5215f447d921b02ee1d8e401886d0b311b4630e89e4804b574c6e480248973117c25244b7934e004cae786d10ec612dc33395a90bf61a6c25c86830c3226f23b1c0130c4657544d844b7939a26d433884b68da3573c4d391d5004b223401280130bf6199c4f2945d0d3512e64e1869a804b57544dc40138ec612cc25a851f0a4208cc3ca86c70d7e009400986d10e2e02c417580af05d212e446c801b12f21dd40cf94e30b76273225cc2330f2a1b3435f802500261b4425c81a10ee60edcaea873b2ba226c4a718972abab19ac25b55d1ab9e57424bcc8d9003625e2ae8c4b31ee51d8ea2e87632b533724446545d8d0627224e1c6830d02270a3b1d45d0cce1a6c25a84b30a4256a44e987631372277c2b786052ba2237aad4d5a913bd5176333869b096612d429087950d7e1b44aeb95d5096e18f4a2e877313a612cc30588fb040a3ddaaebc7632bab26e4ae9c55d1391574605688faab9f14ec5ec55cda176) (ReplayFast.packedGroup 6 0x2474483836904ea1e546e48903124a202c421843708ce0cf44bd810f128612dc6b288e2896f241c13a8279096e52bc8dd8919127206aca9144b787e6253425b46c986d2125c4a088c51226113c47086c907e642241b688bf08322332364c6c90d8209d4139836d2a1e22fa4a1c44f2c9523861b688e0928309dc139846d063a0404aad86cf0d82236c39d491d88da269a481c6cf0d8209dc139831d1342556a471c91d2a52261209bc495026d08e600c802301565054471815b03ca08e410d432f976a3aba09bc90312860cbc23a843721c2236c13a8277003209cc00f84930f5a04e47578bb5126225044a28e6b27220c744b18137128f034c49048e38d921b0413a8273015618a4471494587e624324a1c6cf0d92124c3a58fac92431994ac1491b858a3fea486c6c90d82537ca9f80af0e29236e46d90e106da2652482c5651241240e870899492031214afa48e586da0d644af48cf8d1e1eda462c011003e239446788c491cb09dc13988e5118a11bc18e48e584ee09cc232831d01a9233e73581048eeb083c2154137920a240c09b890c8da7040c4f343b188ce0ec21c5c8e51225040e008802307162494081861703421dd4467861712b61b0436987731dc91dd6492838b0206185c48d4103924a0e2c489810313d224043ba827504f2251c8cf894304e625641b1894492b3113c23b94a926b625d24a3c94711ef23dc1fe8986928f09d413c919f128710dc3c783e88eeb27a4492838b12261b0400880230da61dd2480c9e9124a0e2c48986c10022008c36989010eeb1dd40cf907112b6509a480c9e902062404489410387e624941c589130d82004401186d3128e1dd40cf90710206250c47e494787161a34adf892512371b0400880230da609e413981a10ee6246a4a1c94312de275248dc91b0771250e23d84771252251c4c449258716244c49283f312ee104c4a189592c6a1d6c227897513d125664e786c10da61dcc1c58925122625dc2098943083e0fcc22786610932210c400823d02e249744ac8913071624944bb83f30826429c4a1c4752882250a4bbc97711cb23944f449778c3e477a4b4c47b1231249636486c104ea09cca8787172c9d23964e794e312f50e2e47289e90716244a1f3c79112a50e2e1c583e6896f1b24360827504e60da448c84192a1d0f9e853847b08ee24949be898687170fcc4ed836312aa24044bd838b07ea202c4c3937d07ce24940d584b69203119c8cf48bd86da22f2472c91313d223941b683571202236a48dc46706c62552480d36512d12396011801903ba125c472890107e60f9c47549018cce113c49288f708f641aca70897691cb09dc13995cd004224b40b880d329261d6c83f88b90faa2394850891a91cb008c00c81dd04ea0fccaa4919f08ce23944808986a92709cc1db925d07e6246e22788e513b641ac1b1891a8207040ca13c8cf22dd497613c827324b923961b188e48b3715f42cd5375882259029adc75b1086585c1db519f84f209cc8b5c3b32b960ec24acc95906b624fa858d4af1279429633591aa9def18743544e9bac8e3a6a6b2c47708f2250c483895c88633bdc218937493031a148a84975a6b612624b7c44f214a492a4a3c48d04ea09e40eb8d6492231a1432d84992b06210406990691221250e23d847712392446a138258920f09d413b84911285239e4739455120923d6305960091db1484175851e91c71c5417848cf919e238c47a48cf920e24444ba48c5919e0db41b188c4919f233c1b2894691d723b44b78981080623aa4a0d0b112820d8c4af50b1869a0d5c4a340d5891203527d8c2f922d527662cf922a81ab09dc13c80d508ca576a4adc9e90207040c4bd48e991d227624a1c12b0679035601490b101aa0cbe36482c30d8209cc13a871722cd040e3ae89ce81ab035449e846308be3ec43678275002209dc3698273003e537c4a194932bce040c0a78f631e8a3d4c7d1833d1d5a0e24197895a9f63118c22f8011004612748cf897b0d821b4c3ba82731f610356231845f04ea00440118273127a0bb406a919f122623dc4bd86cf0d8205d439e8ee081ab09d413980d4ac9f1f3449e49438d9e579c36982731d363d8c7a296472926250c1c48fa2abeb09dc13c84612bb539ae39c846f2ab523a616982c51cd5238e474817b11c524460ba8910937357d44dc53898cd64e22b26ce531ea20b247a1564b87ea4222b07d06108da1cecaad482184ea09e441054af815654fa844cdc9295d3bde6bf908928b9241e0bb8179120d38fe34481af2c1d38f671e84ff0a0a3bda71ece3f09ee38f24b8c45529c123b64b883f907ea23b24b8c8e907fa25c2b24c22b08e242c21f3c27504f20f9ab23c30b1e895916052828905d9590e380927294cf15cc5335641855644cab1fc5790aca27ea573c5650ada2b9ab1ec34329420cf2b1dc6d52c061bf428f5639802a002c0825637890e500a54fca9f04ad58a600a800b2c5158d60ca9070ac671e4c32f87caac631a44afe562f8922452296fc30325bd58b60d786051f6d58ae2489610ac531a448cc812704c5589e37090deac4b181434d562383521ed2b10c123002535a6231866f267e35a482d4a43a0e64d1c521561f8d025802b0ec78b0f0a1b52b0dc605138935a641a96091ad1586634787bf09121ed2b0bc17110020082b0ad06920ad))) (q (q (ReplayFast.packedGroup 6 0x3d24028912525ee01ec2c68f1703d2057c6228c251ed21f6417387f52502530a031c0051d62018c3718ee7028a15647d586fd0c760e341958f57000e21bc7a4432b8dc60caa1c6cee7000a3ac403181450ab218ec7d586fd1cb6056401684ff0d623d5c3e388111ed20b5c1c695b9028e27e43ec86ad0432446c2e2481185c24b622e2cdd90b891f1e00281591cb63ac40a28ee71bb23e4c0fb881713f23d2410d80511b1d18ee26c8dd909ea146c28b8e5b1f2600b435881f71eae02243ec87d7223645a427084df0d5a172c2e2c0790b5e4bc47b48f4905a24ad2195c2e325a1051e27f8d74800b3b9c002807300d601dc03a8f171cb63e1c7ab80071e9200b416681471f26228c7b482e725b2030e37e8faa800b1b8c0028f930a2e249201cc5170e3900168928f87000a3d2401c8e5b1bb24bc47ab82cd1dce07dc01685fb1bae376c0a3933b0a023c5c2e085c50b863eac166805b011a1f5c8b49197103a484c1de8d810652499412f825d0e320cac256826d00a2043c2ab87c705ce08840f081b902ba056c3e480d3255a030c45e86530c751f1e40e8d8106524934a6184670f8e3cfc8b290748f8f119c0ad8123061e38c201cc2e91961001677380071eae00e437187c710223e4c28b92391cb60b4c0a6949105c23da41c68387107a16a426784d50a6e012c74e830b04fe205440c87e90fbe001241ecee71ed20e1c72d827b1f5e0edc6cb89f500ba08648f38f8690233b9c0038f570f8e204440b8e5b05c6011405b48178bf601fc169814d0a1207dc50f89f905c20882408c5fb1dce1f1c28d850d1cb63e1c169814d03ee41dc3ec8fab22363a9c19d82e120aa3da44f9834d133d1f1e38182750dc604ec4088f930f8e146c2868e5b02b63e1c0fb805d1b2e3eac7d28faf0e4237cc2a487650e75204628b87c7a47224a40ad438d83f607d47c992111dcd0cb64448f9c800f0cb472d80071f0e01c492c8f9c865b0cb47bc85051f3a0cb47bc86dd00b60b140a6948517fa3eac29b8309244e3e92196cf9d000e48947c340078f8e001c27f8e5a800f1f1c003806189ee3de2003c7c709ea3e7437d8069058a375c6ed8045178e1b8c26a85370b1a24bc09d84fd1f2647bc9088faf1dce00e40b9838d1022205440b881d0fd222741528061054e0cb41958eb1029e01ac74e830b01c6038411a8237000e312c0f380b905d63da41df883d29461aba497cf9d0dc61f1c27a804509aa163416284fd1f2627f48f091ef24223c5c7b48faf1dce00e40af81eb189524968b08faa8f8f1f1c4928e5a8f8f3e7437d8069058a05347d58bd70dfa1f5c40e82a50f8e3e92492cf9d058a3a8475889251d3a00fc961814f102221349798f790a3624a69168fa4924b0b147d589491ef2146c7ce86fd058a25248eb8f789247098c130863d28a524861d392aa8bcf00c428385e6923f003c00581e09233515486b961a92271a0c3408c0692230c84a4a854e921b113c420884320d2200482b81ed0479241e2479458920b28249d349038d2e57fa480c44d2bc123f611692bc91ef14044de48eb808225923d1d6490f45239e2418d6691cb19a4aef48e388d65712470c6772b2109ae36e826a91b71b848de48cd88823c72463c5432bed231637289ec917f1cc46de48bda68e33aa418c49328d1041e516810690430a7c5f246d388d25582367c44d10611b2616a8da48d831a5caa246578dbe24ba1e5c47f079512de349913d25be587213bc6932c3a1ed209ec4b70cb62c5413b813d08e2234451345eb8d261194244838a896f159c605437d86fa1d621c5c7bd2c46268a13cd303064109de32b8c0284732fc41b18bbe827b196460b4137a41258845b74103a2961a6a011c7bb2c1900662378739270100464aa827704f200440148019026e53da00cc4612ab609dc139831d0032040436786c10e75007e13b82790912112a00cc9e904ee09cc230831d01a62f644894011802225544ca801f026e006200fc02904ee09e4a7b801980320d5c47288c68033240c233897b06ae09cc13b891d0206244c4b6896706d24e744a18931116e25743e988e708322432008c011132a24044aa401192aa007c0088497003208cc4628019002209dc13988e10cce4e7445b87d3125a034c18e846712f6361c45e40198d9e1b0400888db2c1e244a008c27704e62474489827304ee24742278011003225344208843108e41a44008dc9107e008c47e86d30cb61a1482b905903da1a6a011c27704f211bc01480908033241c13b827904e600642378e6b063a247c06986650052561cac1401984e609dc48e890702062414491401180220da449e401187e609cc13b891d120e125c360827500220064011827929be54fc11c88eb033e2584aee8821237611bc1c5814f027a46f40ee85e10b7615fc19085eb079e2f1a11cc27908ce577447b401f92aa1b2400f827304ee2474489401f8d92241c1b484b7003e08e41f9841912d222fa11cc27704ea122c19f86c104f252bc410893f0f4e11bc6ee8e16803f007c1f990b0803f3594227827304ee247445f80ab003e39ac36989111251007e36786c104ee09cc00f80d306420c74237873a803f3594227849910862004ac1801f0ca608e245fc27704e624fc2378e6b063a251c499401f80220064011801f2b06248432d89b2896f113c13982770d92) (ReplayFast.packedGroup 6 0x11b4126476586e64fa23b0c493217d1c6e38d8761151205ec570476182ea05e45a8471b96662b0c0bb8cb48dab053c99b438b8dce1c8c139401180220e2a2f5c0110bd509de0088276896f004425b4137802204da369c0112c111b3600896288d670044b0546b1802257ea357c0112c051ab6008961c8ce70044b1d41a9802206a232ec0112c5518ee00896108047004401146158022290a309c0111ad11846008910a8b8b00448c545c38022552a2d9c01127a5004e00880128b5b00449db45938022226a2c8c0112b29163e008958e8aaf0044369453b8022554a296c0112ac9137e00886728983004475b44b3802243a221ac01127fd102e0089198878300446e043bf8022387a1d7c0111d810e360088dbe871300444a541d580220752196c01121ed0c9e008944e830f00440c342d580224f3a167c01114190a960088f08850300443b2427580222202139c0110da9009e008802684bf465414c423790c61b743e7423580ca4862114c63d04c906e61698e6c81ab0b34732401f8cde5052008c01101aa1184014801e802300444ca419f8cd218ba008c3630021058623488d082930c9c123414789663dca0a1c91b1e9505062338ec2823f124c46740e38516366a06fc1f303de3942061c6770f4902fe9da94130f61023630e91dc80c30a448fa405985e6010c177403589ee00d202bc9d304c900ee3cd82da800f0deca0540059f3a001c7ab85c500c2016472d86e5000a3e4c28e80c30e35001606180591cb601847df8f87118a0e0c62083090086015c0038f57000a3de46eb8ddb011a4bac2538ee71f5e3ddc01d8be1109a214442991690fd222743b09197254e172c34385c30aae3ac47e9814f02763a7429d80e3046e08d43f188b70f321aba046c08d017e17ec02c8e5b00c23efc7c38c4104e6015c0038f57000a3de47b480df0b8217d43b0885b10be436c43e811f1dce4c0c0b188eb1f5e4f3c36c859109823a7208fc5930c25037e7b480591cb6001c7ab8fbf1f0e015c0028f7901be3b9c01d81f9023e3ebc5f08615109a45a42b29196823f01849288faa81bf3da40038f5700b2396c0308fbf1f0e1bec62088c508ce015c0028f7926063ebc2c888591e2e21746bc929b1b6502fe02c8e5b0bf63efc7c388c50706015c0038f57000a3de4035806d01363ac478b85cb0bea4a9c42d87f524be3b9c9758acd1ed1023603092d480af015c030c0591cb6001c06f8f5680af13d402b8f490dca018492a8f8680c30014030405980b23da402b8f490dca0b9c8b68faa80b3001c7ab805b000a3de40188dd71bb60b3c02b8f49017e016440f882521b61f7c4308d93011a3e4c0f381f503de3b9c78b816323ce16b47c38faf0ec2465c36c8687097e4884296865d0b1e1b3205fc0050a0a3de202cc0071eae0b3c02d80051ef200c402c884d10ae45a43f08d93011a022c7c981e703de04ec08f8f1723ce3e1c3b085c10371016602b8f49000e3d5c167805b000a3de401880bf1f0e050478b91e71f2635ec7d781430d5a01641524143800a3de425f82290a763b9c7d283af1d3905060038f57059e016c1e180590545047e0a08eb0817f001c7ab82cf1b0201661948fa50e323eaa02bc38d000f00147bc805905c6396c28280051ef201641718e5b00620b847b482dd1e920b0c02b87d921b6446c43181b325c216347d28309000e3eba02bc0bf1dce00147bc805905c6396c01882e11ed20b747a482c304ea015cae48eb11e2e58244a48e9c817f00147bc805905c6396c1708f6905ba3d2405f85050d91038603e90b2817f053472d40598e063b447d24007a3f23eca002c0591cb63e7400292391ead001605f80051f3a48447c980591cb6146c07086b30b9617d478b80071e924bac7b482cb104103867ce80591cb6037e17485c4817f01641968e5a80b33e7408f8f1700b23e1c03d912480b300147ce80591e924bac7b48dd9009e047c78b8d8f1eae0b3c02d826d02c648447c981fb04e605c46eb8ddb095a14040a18eb100e658240098e9d017e033401593230f92533c99d87d90fae17042e187e7103a484c1de83c1077e07940b0825f23824bfc29b814901be038422c82f90869050e02c8f491f3a3764002804f023e3c5c6c78f5724223e4c28092eb1ed20b3c0fd87db02824c9c412411f800a3e749088f9300b23d249758f6903f601fc0d5821f023e3e1c2fa85cb11323d5c16e82d71541047e0028f9d242201647a492eb00fe06ac10f8f931ed207ec371804f0a1a449497392ef255e135400b8f571f5e1634167840b07062eec830819e80b33e7402c8f8725ce0e3202cc2d3000a3e749088f930a02017426c802f000e3d5c02c8f170b9607c404687d722d2137c7d5811f0ab23ac208fc33b0e323e9202cc0071eae09d40028f9d24223e4c02e80590a6e00bc03f804f02c616bc03c8f69004e364405f87d90fae1f9c88d87eb05aa3ac40a18559028e047c356834d05010b5613a96091d3a38dc9764059871a00147ce92111f26013c9778f870b663ebc16a8f690dc6134c26b858d09ea0b842d78f170bea172c16981f100ba01645ff87d70fba45a443e84df0aba184216ac6db005e36441c482d5261917160038f48871b001c7ab432b8d72134a031c33b0fdd00167ce8ee7000a3ac40318f870a1a222472d802d02824b9c7ab8007059a)) (q (ReplayFast.packedGroup 6 0x27462b28a12939f4afc76849cb97521d745c449c9837e009a4e3c56d14e51b1e3638df0937b18844de49c1a342112a4dec0270d6650924ddc55d14b526de18e83210dbe4d3a4d9c0eb01a219043d249af88da27220dcc1b91f79069600b800b034926aea998d50934f130c31185208f4712443d14927aa66249a4d2c8bf04e5268e1bd83f0934303ec01349998aca35020ffc17903fd015e0dd817f00ad265e53e836d1a1926564be859093231af4954498f86e652c24c4c62927a9261e31295be92ef25dc6654985898e153a4bec46d2a2d25ee44e90d292ef1d746a5493f8d0a24fa4bac487263125be8be944692db1b14365874b1b8925ae0c6821c92d3062c07d95ae92b702ec72f420382de009a060c2030181002610180088f8b080c3e2493d92b624f24b2c46d126524f6686893d12ca259e33593f492cb29f469985611a81258e9b18d0c92bf147c3858dea92bb199c6c3495b86da29f24acc3af241d255623c897092971ddc7c84947898618c4ab749459c0a57e24a1c4af0b4d25061fe8df6927f1a0c5d2493d9aa215e453e4939892a08b42328fc30f7a2d34715923512a524ce337933f20b6011c498c48d0f9e03148a4492fa8321b4c862492b8906105498c492988ce0a1c1ba916a924f18b47ca492588c23b0c207838d05263baa3f2c801115e1f92491c1351d651f96101845d0cce008411f93f902be00cc3f2491b898e512247fc70b11fd22263568888922b22d413949098f1e25ca47fd0ed09e623e603b88c091e721a483947a188ca1ef43d048dd889e06dc3448a9e91ab123c3c387b8919f11ecac148b58b0a3a7a451c22d0ca122062438695110229ba134c69503aa09a244ec0ed01fa009a0d4c7a70351167626195a50a9904de24a813684c345cc2ce424b8496063c21c843701de039413047eb9cc603dc33c950102fe1faa44dc6950afe19d411582632c0e49d40ea489988da4e32101c2030aca271a444c6930afe12540ea8dc504d24d5c2fc8619263d221e39c90ae91031b4c132487d892a1e3c94e48778b0e073c0c28a6a90e71a4c00841c7837a071c2e24261a32221a4205826090e321a449147eb849a10dc43482612c0e07043f5840a90d3049c091802690cb12441d7826090c7102c9054861824e50fa42cc18716dd205e34b80108fd7191c3f54187824e061a408c48704523f22101c20313c51f2e90590c528321b4c5b747638f7e19a493046c18f7e1aa2352d2bf0e2919865b7931f0d81061e09181871cc516661968027099a16da101c203134a158c4e344b18ede42aa256c04b20f512ae2f8870b07750efe02280710169008e24980228407080c493868f077e12d4256835712d50efe2cc84ad0bf6188c31483bf13a223e425584b10cc205dc3b1924a877f0efc10189eb124e245424a87a2877f23742cc85fb0c3a188c31486a50406274449389dd11f224543488495268e21d42b8897d077e26da352c6290c4617ec4e8885911f118d619d83f08ba70dd42098d8c8b33080c49388dd214a26dc2b089c6895f130c408875b2b4a38548aa44ad932e12bc41a81ab0d4a12c425688170f961efcb0c86a91dee1df42fd862913ba166431a85d28f971a9440b86670f2612bc34889970ef620d40d58223096212b44dd87bf2c321aa477b877d0bf6272c2e986870f95205e4cb88170d4b1a944cb48598cce12ac25881770ec628922ccc667095612c42cc817711f1205eb0c877d0f7e09d43478203095612c4256892b106a4fd43bd86a90356194c4eb85fb0c3a18a44f088ff0ba605dc439886b0b311f2e40b88728d4b080c4938613122918d64388868895f249c101c4af040635c2257c635095e27aa29ec451129912be3c9853d044a12c425786a50cce1174430847b10b21fc43e587ff1082202c010894d03d6095a430c7bf132d1a9642c86a490b719bc35146a5840621848e386a48cff19ac350453d93d614f4101867f101f1a3c9ea467f8cfe080c35482250d1e1efc351877b132219bc42d845d0d4919fe101880f0d5118d610186a88a7b27ac2288203095612bc431867f0c6a1a2c9ea88f313564fe445a88650a7a034c2b888d510df02b40ad486393d621862288203044a1a3c9ea885b2b7e12c425789af0cc64f0a42dc793096212bc32f87f1115a216a42fc0ad0435216e9fc89b690b31a2c4e3480f8d161efc4c746a58f7e2422219c7bf0d49080e31488f90c3a17ec25584b110b221ac4ee8689040621dc407957d0866216c13a885f121219840bb859890bf1a241018877101e11c401184751315216e31189d088671874311885913ba17ec344820310ee203cabe843313a2194c11284b1095e58cc9fa899888671a241018877101e089440b84331315216630e88590d161a244e0485990e617ec4ee8203896212b40d785ce81030204202820290af117c8c94853a3aa3f5a428c30f073d21363ad958c907f1c0c139483da7921dbc7114821910e2c2a40bc4af09621f2a408c67122de41fc0b888b725c64ae231cc60b1afe4f8c45b8639107e23d23f7c7ef07f20ff465747ef95920fd456d47eb8b8a3aec06847e982fe17123f3cccd1a9a1d746ab47e1858e46723edc06909f2483490188628f9f1a4411bc43504c900f601e82368f93122c20a942a8f8f08acaf1865080231224232867700211ec648f924e8f4b) (q (ReplayFast.packedGroup 6 0x4a06340962498333064a5e4e2d882238b293ac36318b9497623680f524b949a6a99862d0f863e52933c363164549964868b7ca12f0d9461e483d9ab21d2c38488e683370dd40cd8dc3212e104441e52619c564962493c699124d497e3168f8ca4bb482c5b7891f054a091a88cd1191b894966a398dc48c2b1a5c30a4def93e21f0c6f74e21915e20047104ac3850e2b0a6d9c86911812b0e2338db305fa123c1ba822d234e0a4c148838d086a371456188c0924b123c23383750456112c17e91a7081e4b5c492955112e601e4899525585aa00a41bd8090a4a310d4905524f8c0a040a910d3391aee091c31e818510d24882926c0f508da4ce41238861030a46846d949e393c60ebc4b0523981ea104414390a32baa0bf4259809505624f3291ac2b51369489e24380f51aee56bc31e9319268e44b4132522184c621740a84ebf890258b24a0c47b12812436227865b0d0a11ec486869b02063afc7db5219915e57020ffc3f903fd483e057815aa3bf477c1e0520d95b62ad61b18ab4a413044c68051938916464a901c46d01ea42bc39d846d05f603d474e5059824a04a4013490d889e4164486894d0ffe07ccb0a5059a0b2113c48681f9129943e621590f91ed547f601f80b8a39b2c2c20291cca3ef0bec8ea51f196ea09f45be51e781ea381a8f0c1ad08fe45ca8efc2d51d394776150827d1f79476e24e844aa3af06acacc51d588c603d448e94832b5d19ee33d85eaa38f2234402869aa3832ad43058c56a3772e7c3078a928e571cac29a51138c1e347278bcf170bdd3a7e1938e9e8e571cac2254a319462499c5714ebf83d63afa6e3c3fd1b8d38de8d08e3691bb11fc46e459d8ce216723d8c20b0f6120f6235883c84bf1bac12f490d8cb62432218c40308610eae8899294872711541c9439d87560e724b5c41d12d546b623393d8935f107c4d7519f8bfa587a410c4971041215e24188568f9f12343e748758c0221d28cec06f2b750f7e1ef9502877f143c1df46d580d61b524b0c2fb12c1038660e80e0a3330b7ca52519789164dd2703d29f05f6121401484611c0d19ce3908672953f11ec54f4c4d840a57a254bc1e7152d141e2838c4ca32311e423d8b80a317196422881029baf0ff46eb517382ea566266dc0f51b851fde66d8885185500263fb8008a2df182c5b14dd7889e52a2655c0f101ce375a4f3c1771955226e0ea82648ceb19d434a889b01de581a43bc69510ee279c07780e510d2075413149e78d2a21dc8b5887103aa21a44f3516b88d2065c1234c19a2d60d641b28c18a2d70d841aa8c22a2bf0d2c61b49e7a0e611044f39606a29714ccab951258c3247c27fac7010bdd3f6e7fa82c51fb502fe3499153017d444e510928307b217d2885c04509ad27067a782cd1ca11d563aa89c0a1ef15e46de4fb59f6a1d2a874c461281d271e2bc89c6a1a70b347fd50b3898e148a858d1a10639428637383b89f6b0bfc7da42f388420bca84ccf4f05963d7a844c32d044137c66f88972a0ef1b7ca5b50758c7a47f282bc2b71442149a7e9c44502de46827e1c63f0c7a17c2625d21f189509e639c827921553ece34992689f5f149c29086e322d93eae2438a9d289a10a424f4f9dabaa428a7c9c57f1f0e3de405a4f87808a01042db4c4b98961d2a7bcc06d00e24e4a7b4c6591eaf196c5b64f4985e63cfe95f8d669e3b1e24139437d8b0a0df278bd1ad0be13c261918e9d0e753b9e290852700961c4c26b400783a2001a1bec78906f9359e1798d6705d93b0614582f0912f1a4c44b90e727e13aee17d8461274a433a75bc8092739078e0f18e3b1c9607e472843ef8d720fba72dc64d1cb53aceabf8f910b2e3dba758c22f22253abe9a883209d430a1c77590a29d3b0c8c375831c9cdb44dc3984e6ba9d61cc272dd4f9089538de01389a101a126ce17e89b2944b186c9c9439386e605d41c948f591ea435c5124e2388ce42626d6c63f1b590f4e7bd83d31e95387e38586ff0a4d385e35696129bef0624a374dbf8f4e36fa6edc77113d13766030831c9baf07549054dc18cee14ea6dfc8bf0d5936f62b28a749b4b159c6804d97878212da6c9cd3b29c635226c8d4572b9651c2533c57914cd16a62d4854e9b1f19545b149cb93962eca5a5c6590cb62d2a6bdc65b0caa2d126bac4ab16dd152e325854a9ad34bdc19044ab838a1a5425591da9acf1b9438a4911a9c634a207fc0ff29ba24426b2c4c90a4913ee7b884fb1efd33ae11793ba996b16143984cb18a4e148437184d698970bfc1914c45a0c24142048c2fb01212ffe23689a12342062c1274bfd8d72135a5f2c323064201348d04be18d721af435d838122bd2f5e1788424977f1c9c566c0cd0a691fbe56687ef19b12ed66ac87b6959b1fbc56641d983b207440134ba58d322d363e19153084e3daa570c7c322a52b36568840319492b0e7538a0c94b332bc689875d1a0d26ee4dd8a5894f718fc94b4a6b94f22a043ae8a4c948718cc7ca4a0d86ea0fc2398c7370e6209ca4fac6590caa29ea4f9d4c3292a14924f6c5170a9d234e2a688d30aa118e60bc863893d7516c45f49e9899656824f3c64101a1278e17d89e28eb316143ac49e388da4ada4f0c0eb1391277622695ea939307244e449a181d626824edc1c90be201c410d49d79a76182c57649d58c4247da4e9c1c92741) (ReplayFast.packedGroup 6 0x12546f18e2b20ba37123fdc325092a42d45ac84c08e6f119c3e1810c89830d6453043258d2e12545ac822d21ee482c9a3924708ce0064192906720ca127c11391a709821cda382c697092a47643828dc48e6f0d4c55244c1a416125434b934703c205ac89683f3123e497452581ab045a1a6482880f90e6e19c432888570982248495f959f079e4aec0ad85fb00fe47d432d91670402244c3fe888f0d351cde34c95330c5a3e3c3828f8a864b491c00c8467021a414434c87c301f21ce49228b188033119c5b7812324161a5c24a822d10ee41440eb83251956006444d80111496419c24f8dd307e61cdc6df93331b8a4c5c3fd8a838aca2bb23fdcdd320a21cdc357829108ce0c7422281ab150644a40ce84cd247e014c2fd807f23ea459c1008c171b921fea8fac56516b92a0e3b98c8d077120a61a68a82860f41945b78123092a1a5c9a3920b123e0c1c09b91f510510e6e1cd849ea48f15941a68c529ab30d3459140198d3200648284b1986a62fc200cc0190f860c9242bc64b10ad251e0ea88c11a3621a24a2c34d1631215e33889470b7920f641e872910ad1c1695f9246821b1254116810d12a6356438282ff1289457e686860319e9334e2fe8b628fef1fdc6694a5ba2be296a440c6791f9222041264b0d915e2c3271bcaaf18aa182c3078c511b22310a4a1c5fb12853236020815a911313342658888838322646bb897d02fe19040e04c8b8e961c1c2f74c4b8aca322a341c65b0d3627143418c8c96b30d5c49bc565192112a62b28b58864b03e42338953021a09e63828c4a84d302840ad41c3891a0dd4a228413038624dc4308e36803342ac07c8739248a09a43b6846b09521a5c24a81d71b7e10ac00c8dc484d303e413c401981f21ce423583250522006462582fd0e0e09a24c2c12710d2170c4c2487d8b86056a0ebc49526563ecc43e878f03ae28342088ea684d309a40ea85f90b0e21a294dc8af25354e461b68a4c9b1f196c6c7538d869228da9c0c6990b4e4dd63188f94a6b71574520524f8aca29da844c68108ee114432c83fd249d0e166b191c8860f08b4113830708950c3630d908881bb199c3c9845301ba0c3444288ad116e20e43e98384a6af233419f45998ce21662186c0dd061a221285bc463216d080e04f82110405455690f86b921853f860de94d68b3b130c8aa852f0a9e51ac2ce46758cf235da08bc11700be1f920c3c1870ce908de246823685930b247f053519cea39fa7e6c4391f994d3e21c816e9ff3003c00581e485933fe41648e869ceb140c2848e74a6773e3472a81f71dc13b3e039912f013938ee76e8ecf03e238ea58ec00d16394ce60518097004d22d645a8d50a31f058c8c74dd381e2374a719c44105fe09da3dad2bd18ee0d4c5f746498c8619243da8e32a5cf247c8e45119843a0864056862a91ab0dcc1c7487190e2446446a88c90f7a343a88cc87111aa11bc39c80f9215e4b9a260c74b2231098e205863f0c7a0994131843f024e21a4260816ea64f03cc0ad5323843202ac9c252e1824a514296fcceb0b8546961ad8349179937068e78fcf02a136d605686270441365e055908093d31e9cab383c0927324e45b748d5a1c223520a9c0af02a5137e33b919708224bcc26f956a91ab4b8468748b58c0e349a26fc46b09261db426f476ba62e235225bc4b70e5e1ccc6cb86ad0ece22d225bc6772ad636d46e0876d0e9212da2c0c76b13d1137e3b3930d078244cc96f82b5064d06a647086770e8e1d240d483c109be0a042c091a50f56030c2de8447079d34fe344868b1a7d4c3633b81a925be0e32044c4f501114bce397873307194bc63998dc08f6b06a43da523da47a0fc21a2c34505fa4b628c4c0ad23114b8e21f92d7888a0de4b1e5223865a086a71bc12301564b6410c493585f624d44824871a5ae34d20e0c0f510d221c40e08e36926b11b44be80f5048e4b8c0bf90588a77039c16a89c90126087a149c46f05f60c7c8578493231a0a4c49a87490e8e488c321853aa0ab107c82a52ed855628444b0841925d94b963e192e4a5df024c01352e58d2e125497252ed82520494b228026a5cf0d5c64c52e381560542970c36318bd4b660c08191004d4b5e2af8d44a5ab11743ae93eb29654b464048daea5871ab445a4f9d850e107c7ce52bd86d20d5c5e64271876e1e6c1924009801205f2137c26f04e220e295cc66d0f821a9a95bc0c502714ad69b291472c321efc38293172b9e1e42957c5fb0d45445e5df8dc4957f0d5c1a68aaa8baf1edc3da93170e0a35643c885d728b5226e34a889a87f72afc1fd9116957f2a642008abea12b117484a52a987f62b42750c28721463a84ae595d489d74aa427552ad88d236740c285c5049943ce87994872a2a3aea910c8772441443e1c687b8976f0dd41dc48dd87ea2372332c6652abd2ba6574855f15d90eee88783bb176d4aae216919308554aa6b0292a895ab2a1c56a817b15814aa6383910506814a9e29487010a4120864108adaa53b0d5c1a98a9aa1433abc22290a08183057c0605261845611b4048524d8cc653fa6c3d24d1b0d0c1e930830685530c1c1549258a2d7482c4308b6f039a17148b5886893c708ac048837b13c54a6e32c94fea52f0c040135295808e562a926c17527352e2e0d881af171545f68be9542a44311b407a924d2441)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f962b28b0e8c9315fc1168671138614bc4444637866638c22e8c2fb08ce526a2e7c07b0385103e87b83832ba200aa183c57f21e1093e2b28d3a83fb12cc123402b8056419420781fd005600442e78ae703fa00ac008893700324fb454984810ba22b446d790691116093c18345d18b8254cc5b287e51f6d173e2e08872881f07f4b1f43078d02170434d8aff12862a3a127c65915fd07f6008802b126e0064828860508be17041838481035e3afc31b86590cb617443be86490906103c0fe897311ce4f2c8f1807903ba00741178e31049e1dbc241883d0f72191c4a78dc32b521c946f28a66849f103c1ba845f0b9e194c5b28e25049d192618385c103be3afc32d86590c9226746b98b6c8c933afc32a8659035e18142e086990c5a3cc43de8d4e860f0c1c324865925022234828886b1b563724583486b8cb24a043e8c88d115e57045be4649860e26745d94307a0a2117c18386592502223443588af2b8219241ba840f145e2df45838e25124a05c43ad9431175119262e086990c5a414430281df0c921f445c681b11e1d1f464488b068c931964940888d115e57048308b7c860f414418385cf1765093e1278a2b0d9609422e7c48908be19dc3de8649280a20f4979890a860f170434c862d20a2077c5d9860511be1ef479881b1069a2dda015c011126e006401583070b9e0d5c6228b4b1d7e4a045cc8b01161a2232183c937060e173e1ab856515a50c1e01580110b821a64302830720a100ae0088937003200ac55f85cf0fa20d5c5a547d19d7e27422e7cabf13a235cc240898b20d2222c75f919f0cb234241a48c58805700ac00889370fa2173a44ac3571289203602e92d28fa31f4455f47e5836e2b423e8cebf0cb60d5c5a445cf8032274449b419b86c62aa2015c0190022306449b89d10056414423585c1033654cc2479417157e07f60b884810d02170475f81af0c6e4ec42e883f30efa4b74abd9132805700640088c1908d624dc82885c103be1a646b9941701ee54cc3168171157e04ec24086811d7e06bc4c586371d264ec440685d10ffa1f440fe85cf00560b5c27f86f70aca45ea008c9370032312c008890923d2249c5d690510aca43dc09d88f1112a350c4df87e491e323c45ad492791be4142484c93700220d3462e48f1a7da24f244ac6990bf626ac2d384af1aa921ce3de915b124d20a60ac81570126170a008cc4b23d2312c43990f7002224da307c68516ca1a6c44688012b3a33a461a89791681004682893ed02761a4c3078029002220a408d88f10bf622544eb48f18cb212047db81ab1212260cace8a8b11e21f924c1c9830fca2cea414c0110cb21a4c828848128fa17ec41488958afe19c44f58ade9053120432c8d1e802341443498011090222542bf867113d62b7c2fd8aaf02362bbc5af865b10512b7e2bf86931bb61ab464595d6955f3d5ca3e494f8aca2d7a44ad0510d2600442408b651a3e046c4eb8aef10533edcace81ab155d183e82886930022120444a857f0ce23144307882902362c7c4a78e370fc920a632c868504b251f440585fb212a2c8a307cc5120a21a4c008889519ca046c86b860f105215cc6c88ade8c1f183c6ac91c19b22347286bc6591f571a1469e4ce589021a1412c921910153146828869300220d342b28c54955f2424672489589021a145b28895069a4704a3e869b0236223458f8aaf2b02314269ec69b2432223244acb6509021a1468f811b13ae34f45778b5f0d362254403897918a9347ea3e8c438aca275a426c57f28e249ac68f884d188521ce62591e910e53e7604f92ee9e2f188406080ad10de0564748c6d3043d21ce625801921ee2a4c4398e9120a23c5c5d98d9116f13c5e4398e9117662ea440288f49d2341449f68b0690e721cc8284e19a1ce3c5a6f1c45d0d0a51f47db869b21ae00ca681cb6527320d2408d8c52931b2d2c240868528fa1a6c7db811b111a2d0c681898d100230fc0194c9382b6055c03580b898d3055c9c1815a8fcb196c24086851f6e51f434d805f022a2234457884b0fc9312e5ac8bcf8aca34025cdc565174d2de62b2857317352ca638e8f9e954f51f408d8d0093a30d5c1a68b78928f15e44e84817936202b40b891d7043d1a0e05593cc838f0dd4234818d27fa071c99144b1a33e4a6c44640c18c4226c2019c05f018208f2004c03300110e6e2b28b2886230d8c553430789621ce492f410d86220c3c2a7401996b2043400c8c69263a31e200cc10d16b2378c634905118f2121c833845f02c2482c0d583070032419424f870514960fcc55e8e91165e1a0c44787fd040201fc4f28bce860f2af461188171926058459784590cb6121c833845f12f208f46258171060e19c45b781230d2e117c243822d2252251c70c84cd0736438a649c80711721594ae08c929bc704346f14e918c0a325a6f1ca451ba7159c6484dbf8d2e125442bd34710f9043608687368ff703e42308b6f0246125444d82691f551d5e362949e8e6f159466144c98d2e1254338885711790c963ab83808523116c61442718f9a3f3c15b410d96b2125419287fb216a04320e1c8ff1d6a3712086d20b16de048c205809f092a1a5c9a392d90376070c52594410d322c6423382d505223e74748810d0e6e09c49028705099254dc5f844c9a86e13248af4b19869a30f2490cb6f0d2e) (ReplayFast.packedGroup 6 0x4b62151c35d06ce30f211ac35b146d0676249918d08ce06740148090807b0e0c0158699046a0a8c3e1803d0926463482884671bba024487b819d88ce0bec07c82830ba20c8c74e819d004d0a8e01e83830056414470380f921ed08d601e83830056414417d87391c460a4a0cdc48b056628320c4c579139904f659c876d1855019654d8363152900f68288065007a4e0487b8161070600ac141840f027a17ec51891bb0ce2456c183857f0d0a3da46ed819b0546025411a8d1b031206ac2db82af021e095440588af0ae6159442642af82ae15247d342a38e3a54d405c806f1515066e01e90f702c204f40328a3122b6103c8dd8685070600ac1418e5d165205646c58509021e08d468d818903563ba412a81f720d22a24a4e8ae4827b0e0c0158065007a4e046ee90f705061a647ca8a430ce2456c09e8b291b1608d468d818923f614bc0cd92c11f3e0bac1749475076e1cf42d4419b82ae150c7d3413d80ca00f49c08699081e43dc1c1802b26d6290c2bf858d1f2a377409d85371cba0564087812902b6170c68d81d10bb6177c09e922b1f120b0c7bd84ff101900f687b838300560a0c100803d0bf6310c2c18df6807b01947ca89ab070600ac87b82830402005c03284f50276103c1948e5d02b200f40cd848b0556465c71684111eb213cc0e891b91ed63e2477481f50df600b43fc419b9f2a103c34c819b0c5a077c68d419b9cba3e5427a8383005617047cf85170a223dec7c4803122f23eb419d8f58807b0e0c01590f702b2043c0328e5d1f2a0a0c100800f26d613d46ee813b081e1a6409e91530c5a163433884c30b0606247bd8ee90b7a1dc401e82991ed61b247a5413d885643e47b582d7027a4e640cd947c84774a9c29487170dc21b7c714419b88fe2f7a032d0f7081e0e0c015869900ca066c245837520ca1f0c23593c90ede238425b84df0e5e4bcc4f4876904e60ad450691e305320ee41528340833701941c1802b21ee1a640cd87c308d61dbc47084b713d2103c0ef8d1b070600ac14186990402169c11d419b80ca0e0c01590f70506103c34c92370336077c68d82010b4e18c438e8f8a85070c04092853101d2034211dc6311f1d080699c815902b604a42e1419d82524b5a0cdc38300561a640ce923703350676032857f0ce243dc1c1802b0d3212dc3e1947f040227ac3b884cb0e3a438c0ce8189074a1bcc01489c30a62150c013812902ad08d62e18027099a0674050954c840328bc492876913ad066e25b87c280cb310c032411d8e1a17d2032c69921ee103c1c1802b040218b46e6806520ca1f0c2358a2b261a047426f819a823b0dd4245846b109e464c15a8335023a164c3228e9e833711ac515930d06ea122c0b08a0d23c60a648ac83b90f363e32032d0f70d32080431683830056124c11d92370f8611ac5158065033649c47c5419b855e0ab46e6819b12365504092863683371c547c540658d320b0c316840f03be3c3c09d8f4f00ca066c72882eb1f15066e0cd8235000a1e9c7c7419b8706207c412911b0fbe309476e83a507523d047c886db005e0a0a032c38300561a6491b87c308d6124c3168dcd107a112c180884f081e077c7878f4f00ca0b0c1948f5f10d60f0c1518823106e066c04a8027064e38ac7c7432786820c9c3d3889083370f0c72880df0336102211dd0f70402058434c862d081e0e9c5b2823b111a20041bc84a9085e1ae470692c702b112a67a78f8b13820b146208f40874f103c3de8a2b08561a6431681df1e1e0e9c217cda71f150e9e7af90991e9e0f0c2b28be286f3244c47387e5154a23d44bc8bc0847712a449f869a84030e0c0158699096e1f0c91b83a7070600ac25b86990f860de426282010dca1b8436f854f01a608ec28e8f8c84770e0c01590f7145e419491b845f02c212dc5b28493081e183c70d953102e2471c400823b23e908061bc84c5081e43dc0b08383005612dc34c87c3246e51fc8328a2f0d761af41f98b6509260804aeb8e1b1556043c199852d00fe053c6b6916711ce1f945cd947d085e11fc93d8a988a5b14b42ee852884030de420790f702c20e0c01584b70d321f0c91b947f20ca0fcc22f869309261e9c30780a3012e1bd410081251c5638c2100c097014601fc5b281571f16222406985130b0e17e40d58b9b0d0a3edc34d842f08fe223444788010ffa08fc1008a848c1f05640ad8125025238ac07986f51c610e9e38e86331f150de61c1802b0d3212dc3e18a2f21ee4194a3f923708be05845b286930926103c99989252bae1d1c1e0837925860e9c5548a8b0fca2e6c342869b111a38843078aa495570564963834095530cec19a92c902b12a2e8b3933513c9249624987a70f0a2492517c7490f16575a515c6b90d764bc24f7c579141527b6700873c93d7515c1d4947093af0f04aeb49cd8aca294a4dfca15035e27ba4d5c51d1f3d262e4f6871c93070da41af8aaa92e7525c44648f7aae2273447b8e78929f4434939494589fe40aa4a1c63f2781249e16b8f60924b233470d490b808653d2484d0d31d1123c603c82be91cf1594602489186fe0f02444d297277921ce03780b28edb116432d823c8ecf1c443898272807b0e0c1d192ab074e0ccc7a58f59058a00f2254d19f138a12a2193c76d0ece0c9c1e0945e90d70a34a4595d4907b11141bc83c1067d)) (q (ReplayFast.packedGroup 6 0x30ba0dacd310aba34ea0cacc39069a31ca0c4d20b16de048c205809f0376121c34b885682bf0d342b28b1e827b17f4af7411ba62e532208cc357165d04567fc95852212042a088c191014e088206dc5350cf9017e141820080670a0c41481290b864f7c0134011821e380a004c00903120e0c26f80190022251c0198363172d00ce01e8195083a36d45bc401187061b6c004c05f00223da40044011831222c401e40098706137c008800901b6017c49b81890b8200cc08883490bf6057c5a441118692344a019c38309be0044004860300be24dc240803d031206542c6868103ce071c624875b1b9616da004c03d031222c400480db00be137c49b8b4b069210ba004c189007a22c41c184df00221a0434d888d100224dc2408fb7036a222ca3e8119022a046c06d805f0312163401e81e7022212041c1803d03ce2c7c61f8033047a08fc4ab800882230d244c640db80be0e0c26f8937090200f40c481950022170400c8d5b08be107406d85fb1ed204442ed821d0156024cab195792709044602f8189070600f46ad84df0022036c7b4845f126e12040ca858d0d02079c08893870eb6071c09e8b6d141656344048dba838f318c591845d0c6e41fa088cd5b1ed2079c08889ef027b12042c686810ed2116454086371095044630184a9146e31243ad856f1b96313a06dc03d0312356c02f8f69007a107422f818909be24dc24081951f6e06ac06d9323087e127a06dc38309be0044340869b111a22bc49b848128fa046c088803d08be06246ad805f0b1a079c06d93870eb604f4ac68a76827b28e450188c31bc5036e2408fb7036e044452b84b71196378a02fc38309be24dc0c48011007a071c45880db00be04f41a4803d11c617048af8cd9242a45f46d7413d8706137c00880db00be180c01e8189189248542db40db807a062445881c709be24dc32d889480bf0e0c01e81891162071c47184df126e12042c680110d0217040f3947d0d363edc08a888b111a06dc834880106960d2459c813d2b12036c02f434b807a062445888e30d922c5a0e3c99d03130e0c26f8019126e06244e891e9007906262d3838309be00442e08937007a0d2c37981890ee210220c4c35106960e0c26f89370902169c0c480110d0200f434d8fb7111a06dc45781c716c62db42588b48838f063473181c70fee0d2461943518696169c1c184df0022170426583c306a20db4a1b44cb9a120db44fa43c389be24dc1a58111297d0d2e0c4838309be00442e0803d083a0d2c1e185fb0996180c2fe818d136234821e1c34b070600f42d386f309be24dc24081890022170434c8fb7035606dc397818d25fa2cfa1a5c383007a169c37984df002224dc1a583c28de746cc5b2434b8b8210241a5835087870e0c01e841d09be24dc24081890022170434c947d02223edc08d8a0b035606dc0c6896b0bb618ac05883c314a5169e1c184df0032169c0c4803d24922c1a2d3c18909be24dc01e876f2492169c32a8d7b06922c822d3c38309be00442e08189007a4924265876f126e1204a3e811b0b4e0d245a145a78706137c00885c1031200f492484cb126e1204a3e811b163d12de2408fb7022206dc50241898706137c00885c100320624aaa84b704661a042d38bb2896f0e0c26f8019031224dc37983490ede2e5a0c4c1890706137c00886810b8224dc01e84810e1a12dc3b685fb0c0617f46a78d21069250dc20e88168edb12dc1c184df126e12040c4865b0022170401e869928fa27147db811b111a06ac400956d069205c43978d00896f1c341c184df126e120432d823300221704204947d023612dc6818d00896f08cc1c184df0022170420484b7111a200449b84810cb63edc0d5947d02361c340c4803d0d321cbc0b8802118a91c361c184df126e00442e0870d0eda1dbc3b8c349286d1dbe965803c8edb0e0c01e870d0cb6137c00889c5111a2004ab681710d3217040c4893709023edc0d5872f06922a9a397c41d22311c361c1803d09be00442e08409126e120432d947d02364b2c1ab8c368d930e0c26f8011126e120432d8fb7036e51f408d8c2c83130e0c26f80110d02170400c81892aaa1b2437941898e1a196c1c184df0022170449b803d090206241ba84130e5e1da41a889c51f6e22340d588012ada0d240b88a6108be37c23b4c96f1b751cbe32d87688e1b137c60c803d0e5e1c323b4c5c10812044451b472f882635f2386c38309be004449b8189069a1bce1c186db89be00645be41898902062432d85c10d3206dc7db85791e791b26a1e8a148c6f22b445b90690fa618da12cc573169d057e8af8025095e33ea02fc25904ae017c0af817d0fe61f144bf81b7132518de12b8033a0d21e4c112825904de00ca307c41f06ea0aac50890c92a16009c0928da88bf30db454045f58af228da2eec029079d176e11082190bf6553a0e3c413038d16de2b68c4e89bf137c2d4c56518a5169e5b287d10d35164e058821e8a5b159467844df807a4fec2b283631a01132e6698b668813102462e44b7938a467c59044a99646318c61992d120fd10be32c865b1649103e2b38d3a881317f462b43c3831a11a41ba841327090ea62cf83ce874f3694530423586ce08d21bcc1b7153d047692b811d057d0c9e6d78be885470834905423984720a8c1af8a36860f0f049ab42af8602) (ReplayFast.packedGroup 6 0x108405582590cb6056c0ac80d3021e56243ff880120d2223412a869b0356461212cc1c7017e356c12c43798ae615941af8bf4864f44148b3423f81560bd417687032202005c005807900ea08fc0a8871511c25612127c0ab08ca238414e800d00160124a554195815a189c47084c3254e1c5c29440bf817e315c0ca80bf0be906560ca81c727da02fc2db4195817e0654127837929c6318a127c0bf064e06540e3837908aa093c20485eb0ada19dc6274379817e2c8a193c01916fa02fe2bc80bf1b79093e32a817b0785057e7488220827b02b474889b0817f02fc09e81c70842071c9f6835f18061574605413d838e02fc060c463281d02fe127815f064e0a5c09e81c70012195430480bf06f20304a71824b8aca3522060c68516da570445690690182105c210824a818302b48c480c1035606fc0e581a7167e011c23f942d02a10de64888b52817f0a5c0e380bf1afa159422983f3082e1084605838f19c502fe0e38297064e11940048d7d29da1ef4210937b0f3e02fc1bc42a18aca34720afc01917520e6c0af8327052e04f40e380190c120a841c08f16873700645d481c702be0a5c00c8d7d0703114c1f9841708422e448f888d4864f04f412785fd13310a5e0048736827b0a5c1cd8009038e1ddc244813d27da245c3a090b7064e15b46018d3104fa1d747f34327801215b465f413d852e071c1cd813d00320e0421080ab064e122424f84391b1a116c32c83f5081e2d8c67383c308fe0f82207cd7f116e1f4ca5991f487eb3c5c2b982a0864f0a5c32c839b00320024193438180320a5c32c8fab06be2dd2193c32717110a5e0e3839b09120e0448b8296870300641cd8009070233421f0c1710bb50e061c08bb287871a144b9869a8497114c8418b3f162a092c8608796873743840e3438f86e609f41c7429786be305a09ec56d027a071c9f69050827b0a5c5b28019001204f434283271a7a0e063428b6516da353ca1d94b2864f1a1469e8cd0827b2e245d48bad160e04f45d942a196062e745d0413d82f604f214bc1c708ca00246c782970d0a0a846be87bd082e10843cf869b1e96222c13e9069064e30421bccb3f162a477459742a18d0a332c34d888b20d235f46d7841719490a5e0e3801900122e8c5c48677091235f43de87a1082e108414b937b17222dd48f892cd17020a847de424b88a609f41254355839642021a8c36318a50d2e6618d7f1a750cb62b28b8484970fdca79423f843e086431381a6847b0d8c51b423596ba453c59742018ae614b20e3c1a9179d06d61fa837883530d8c2d4419380322e6a0c7c48f07e1057e00c8b06814f46bc6e240198032271c053920b03761a5c24a934716de458c49c8a9d02be00640c7822d001206a40e3864b032616448df913522aa371482e89ec8327192c0c984cd0b7643d49a941a982be189c00c8a66814f057c00c8697092a063c00480a7036a2dba0c7c18f00ae4592053c01902be002405381a90d32299c261862712be27c446d95191c5106a605389530d321f0a053c4950d2e00640af800914ce130c31381a911fe257c2908b6f014e02c48df93330e66153a0e3c6710ca214c42cc41a992a6371424a86972416458c0dd81a91bea4c5c1c081c68353254c6e286710b221d243a38193099a0a040d485bd0f3a152a0dac1b50402186c2bf8695038a17c425580770266515c29880c521ea44d20dac61b0afe1a540e285f10922455c2558077025a06d2100c61b0afe1a540e285f123e61c2c11691290a5e0a04a2b95a109560f3c9b684370185071e298822d20e6459406585f7226906d6196946e8313160c9354019a2c600640c4834d1865062600c95d122c631c200cc15f038e00640da81891a2906d60da8c4f0abe314a0dac349163100660af824b2ba2071c00c8201036a06269058b6f0246102c04f84950d2e4d1c19681890b9e57448b186271b6a359421087048403308c63c847707ea04645288c88838f125434b934716de048c905840b013e06ec43e41b58ae6320206ec2f9044603720c4d443024e048c19681c50c36217c2bf8d7482bf1a640af818922c606d449082352416125434b822d001245940e384632b5e112c99283e112d9071e10081c6846b06d434c815f241606ec24a8697268e2dbc3e588690b8a062cad792e4840308042b3835514b508062b3856f1909071e4dd81c7142e15741a48a32838f4d6c51f41b58d32057c0c495d1138d062690581bb092a1a5c9a38fbb0f9608b43f5867900ae3c8c44e865121a21d4c8c14057aa02015c0dd89590815015e248886504ca05fc02b8645269d057e0c4815f081e29e20c4c15f036a062454e83a68313057c0c481c706aa374a0e3d38d148906260e381b502be06242b3836118a506560048c28831307140ca94b31002210c4ee8a55046a062451341c7836a2a740e38b4883131e3c0c441c782be071c50541b582be00240da8201127a1a042fe919f287a223440094b3185108060af89ee838f0d8459141b582be29f48cf888d1002002450594b3149906560048a4c83131064a17415f82be06540c481b4832b057cae881952ba20d5c1b18c1e82bf574400c8fbb02be52cca718801111a467c0e389390312350c2ae8d32838f574400c94b31002210c8b18fbb111a467c0e3856519f9057eae8815f0735071e4ee8c6d0692))) (q (q (ReplayFast.packedGroup 6 0x6d622b8689098206d467344c18d12089422b8793045615f432f8d7f115a1fc42958651027a498411e8361036a30ca02bc371059e506c264847914c2341c6bf88ad0b3a2e5c02b84c08b4f1584680459da0d233649048e02899317e468942cf859e0db416784c9212d0b3e1678599847a2982167c3710d1e11e4245866f0b8208ac23682fb059e417c83090fb20b644dc00b82b30b16091489f90be8723397c5134371801233342b9847908c650241b8859108b20d742cd43718012166423c857308c650242428d5b04560bec8308969132a4a7c9ca8ebb07e6112c1b8813d273e16742ae87e708ae1d1c3d5913f0ca2194c3cb88b3105a0e4413d831f11b22f8400b9177277916769cf82968b3700246094599a80e15ca1e4ce0329960f222c8c00918bd0d2e3e1834a8b0300245d745738a9611622b6c009003629fa2b3c0091999159621b8e0a8a9700246f644798a960db423c454b88f20d5c522453980123822248c0091931098632f875d0a7209846bf447988f24d8c2488c1909934184260c57119f5124623c936314c111e60048c9906b2116222dc0091a9911660048a7e88a70024687434b80122e3c52f432d801233fa14bc0091aad08d603c89de840310dc13241ff85f6119c6ec88fc8353538c57a418781f2433a081c75b099100f60ec85f28057119c1438a710e62366a004c0090ace00f2004c1ff030e414401582830206124c07c82fb001204ac46085650ae605546598153267207349f04009830e002408182010352166c196890d166d080608190f720a219d414b41ff82060a5a0c3c18703530d2c0818cae830f040c9c8402b96b2040c1a58491001200ac6574103830e116c82890f7020611e42018453035207fc0958459118206ac933865b1b0e08042d341ff88b611e4229856503fd08062fd820083ff2d74648865b12a906a60c3845b20a243dc23c8453035211641b184c083534644a2e8841108641a44009455046a2c1a081c47921ee41440c38383020607fc0d4410388a6363c22d8479080611344028b9b08f624348b7810288a7114c87b44c1a4ca2c8a237c36d0479116e0c3834b21ee002456d8ab520a20d2c0048adb08de03e4443932888a74144a0e8186850329d4125c55f14e5080634b822d0afe44a42c0852f0a621ab43248dc5247e5694383828083ff11bc07c8739215642bc97c944b0e9637143a787790dde0c820c3c45b20a208040ff863904961a5c229818721ee216425a83a786ae32520c3d0510696341c0c383a688a7092c22d81ff08ae1964100905103ce0d2c2298599132d12461a584c118f1092e22d81ff08ae12442a584030495152e32c834b0d322e5c5708cd91302529c405449188b607fc22b84790806124432c9281175a2534a538842892319642c8447986962f3a0ffc20108b612445d9856d03fe32748a290f683ff116c100834b1a2611342018491176615b48288479093221143fe854b10b2482ca268d4f035633bc30581fe8adb0d2c689905103ce114c2fc449188b60d2c689844d0d321a1448089410ada3552229c34b0d322164934424b83ce0e0c1a58ba48403114c22d81e706961a64125820108060e0c5a6445388b6092c100834b0b3a114c2d38b6688a71a0430289192112114c2488b3f165e0d8c0958b2306d2258458a459d88b6092c100834b132e24642b7c36d1415080631c905106962d2468389191a1a3644100456d95c233ba1a5c34b21ee002482895d127da15b407c819d11be15bc2d4859b19a216744058565170a260465045a988b643dc82893ed23ea15b482888df0cb61154a2a8e270495116e22d90f68adf12242b78749246915b6870856c8b4f24644cc456d852e43dc82893ed00122a0c12586390ada15cc2b28b5d1a82470469d459d9b922cda2cdc565158916669408591a94e22322bcc41527de4f6a2b7c2fb08c2433c0148e6c8abb0bec879434ba1c215740f3802b0e6e0d2c82890f727da47d21a5c55d28aa201c45c824b0ade43dc0f3802b20a20d2c425856518a61fec6a0434ba8aa201c45c8801111a079c01585650cb220141a58d410d363644889456fa1ee157482893ed0adb24648fa455d8aba2a0a2b3c00921ed157649b8359001236f22a5c359249d11f623e88ac87db1c0c1f6408190061ff4040452d80da077226fc4290179132e4e4940d004d12de8b38bfa896317ec2cd44ab95aa279c254c17502f22d12248c40308f2462a232c9030b15116e0048a8288b303e439c846f215d114e5838901169110be1558aa08787089c24f42a1803a0f0a13bd4230e8e09da004c2a10012414407c886e881f071410d42a18ae60a82204c7a70be50fd623f847b19b10f8631392228787107c96c91ac8737366407a815a8527124c11d918d0526416439a92e30052423a138c2c304e10e3e2459428870311b44f143798cbe1d920e0c1c124b90c9620f868284b32864895424fa3ce47da11fca31253108ee07885d0838f118c44041958d0a34fa0c9c93718cd00ae1c1802a827b05b419240bf8586415a00cc2072bc900262b68193189e00240c985f48013002400c81c7017e04f40c985731891064e2bc8dbd038e02fc0c980090032414409ec195015a189c11d859d084204f4aa0423b898608ea0cac4651ab606542109409049e4f6c11f419394ce071c0c9868506f2) (ReplayFast.packedGroup 6 0x245f7467780123052331c009168d196e0048b348cb300245b0465580122c4a324c009180118e60048bf88c2300246a345f9801230222d1c009190d16860048b2c8adf0024647455d801231da25ec00915d50f4e0048d44870300245d84315801232e2144c00918fd05268038f2b0b92400a096c42d16162a5c76b40e38016005c0a487a480f701ec03685228153282c5268a7914e64b5454040199f223d047b784bd1db9001ea7880e30556001c0548961003204b49284019800e13d407194f10586006414482eb05ca0c8494686e91e863a644a48f708513006420c82ab29e2038c31b846105f6428c4b083d30516056c21c8747078245dc1c68fcd00e6077457092a1062902a614480a907a5006615580e329e2006483b85b280330aaca7882ef051616ca003c0e329e20e0407194f10c6e15744b0931f08da118401482fb21462efc155856f062e28f417882ef083202d409590590032001c2c18f9f0f5623ec3e140199e1a3e7c17784190f4e1eac3e18fcd2b7e006438d8ede8adf038ca7882ab06420a2c2b784190b6515be0718321223a53c42ae82fb12c215bc0ad94f101c60c8414582ab05ca16ca2b7c48b0ade474c05a456fa63e13ec0a3814b14c915764b094f101c60a24190928d0dbe1ba498f82c31efe3a647b889511e850f4e31c832087031bf483b8714800f068c003862e869707a477443158eee1d62071c315091611b417d822b226e03d4a78896107820e048d1828b01c61b7c51e431592c20314a788bbf05560b0c184861108c2119c18a864905e20bb4ad6841915d20d2c09480f105aa15743898129087a1d1c1e0838d1f9a0dfc0e882a50eee0f4c28b85a30f56397477481f71f290f4e2c684f5289216843d583d28abb10e438a871f0dc615bc0ec855c8adf4c7c21e856f0f861e9c3d58fcd054a05ac32886690d3e00144dc871b1da63b6476d957f1dba1f6c76a456f8012067c45a9374833f1a3c354819f0d4d0d2e4b094f10c221184233831b062a0aac32482f105da0d2c069856f17b217e21a5cb49069646a40238419087a2efc32a868f0782196433494888cb312ac52c87771e0919568d480470096106457486490e264c7c32a81751c7a33d232acca9148e15846534649818a053ca6d4611a9e2258415582fb0c2204a492a4611818a58e4a7491a929b618441448639a51a1b7c178463785f6539c85746358cde421c29c403d8f1e00f230dc78b245d182e30e868d27a9182609185cf092a08b43b581cd086a162c99c89852166194436f92bf0e2e1c8c3b34343919a0d0a302c6912292365431d46038dbe4a322fec493264117ee37294ac8bd7359c38e4345850e119c85183450efd006e004801a8b7b122487543c980122daa1d3c13b0136015c20f89af031a24f41bb93fd12fa03ac4d089c901320862130c66f1b39095e0088452823706dc834882f0791045e08b825682331bf41c7401186c60042053c0771d6900462ce85eb00222d9c0048d511aaa1a3ca7189871a95004600485eb0b3a00445b58c5f0bea2ebc46e835719da32649768369182500462ce801126ca4df4116849524162dbc0dd811908e6248408d80a68233482c0dd8b6f10d2027c36682d502b500462ce85eb002204646318bb30d1e0d5c64e89871a9e0da4a8f8c1725da33ba08cc59d0bd6004434781190d1e261c13094e318ad098634789870f260e9c5d38ba90d0e05ec2be826127c619ac95743a791ba538c1b485bc8233261ca7183a680232c8c0088b0726ca0462008c68f06ae2cbc5b6898716c60da46bf8b15115a4bb4a8e906900222cfa258c75d0961172e2e595d3000917de056871c8beb574497245eb8b3a2cdc668836917ba02ac70a815a8bb719ac47742618cce088c5d48ba302f615f46bf88ad116e1fc43e9826126cd16f667392ed181916a605593be8b3b0024a0d88708acb015c49e94430aca51022ccc7a722961ab22aec4931f661e3c31a453981361664265c36d212d13269a88e750a0a406a260c0090eee1f9c80a443f8012349a04dc46f12d2015c49e8a9d08da026c17d84852812501c9ca8e5b1d7603ac4e4843f0aba10263498408887f11bc04d846d2812015c49e8d5b0c3e18842ce409b80ae24f400f809a839340cc81184f9207d026e004843f0b5213242378057127a356c33d859d0eee1f9c02b893d0f1e1a4c2378489293219ec4b4906108da08ac98c83f301361d54260817f037e17c410d85151f35026e00481c90a72026c10d88e902e230045f38bdb182a198c9dc443f8b5211bc4b48057127a2a7448b89d3087e132a2d4c46f00ae24f46ad86210b521676004867b0eee1f9c2ce45a980ae24f42378969153a245c21f85bd099716a426545d18392084c038905b0c7e1afa2dec057127a11bc54e8099026a16de71c845889930024237896900ae24f454e8d5b0cf612243bb87e7122e167431089d5099205fc01385a9826a26ca2cec71d1f3514e6273809b13e513264be846d20b6091c4f08a7a898311b431f858717fe396a1bccc7d18ca31ac1bc8c8288f3015c00f893c88df015c49e801f0ae50dc622c853908a50b3e0048b8e836b0024676405780ae50842b6405786e24d8c02b9391195d015e1b8936300ae43ec237805721f6425c530405786e21a3ca0d82cf0cde11e42648057036a0db450a89950479)) (q (ReplayFast.packedGroup 6 0x123c887486b95ae0d5c55c412d834604b2432cf131caa07a477048639e2a07a47714847880e0ffc66c4829880e0ff45f4482383f63c3a0f6ce3b03da07a40fb8f0e83db39440f68e4290232884a328526900735ac952909c8fef19ec1ab868281874f14268907b018519063208e948fdf004452c47e38cd657f48e18647278d1e9632091108ebf29eca0a46f38cd61d7c9ea46db8c22157c3fc453385fa039c06885331e111afe347844105f60bfc5da93208d0f05c443644338d1e10ca130c469267e09845b786d32415198633389708c5722541b4835f0d7d06ee0dd86bf06ae2012309c8750f49180602681368bc3215c14b4553892213361a685908547200c1a6880684af1dbc1ab87fc83770d341b1855c810f017404340538c26175c2f08697092a57445b7920b22c63eec52582a3268e481409181bb0412218c330868704ae127c31584610c02170c26680531e92154a343c5c502b51986ae885e110ae4c7497246138bc2175c330920b03762dbc0918f9d10c657448b18a4b1f76184c110804f009a23dc17687048c271984309920b03762dbc0918f9d10c63eec8b195d108421c1447b86158096056a309d5d110ae4b92306c353069a1a02300c5630ad61fda2f0c5ad0d9a2dbc905812303763e7443e83c30bae158c2b58cf68baf10fc1e18cf5087e16b61ab837883171b34348866f0fd2062c434960689bf12e426f43c387864ad21fbd53b1ad10f0e41a87bf2c321784354437986f258c49b285d70b590ebe8a3925b2c310de63df822285532c9c9d48c1a8447088c15482498d221dea111c22326ca3252111c2230c020ebc9b28abd289a0f0c1118613241606ac2c683af26ca1834597822d0d224d9424a944d07ee292c5b781231136482c0e78661268e19bc43b85c50fde109c1248171009e01041bc8e6f257e17aa306c44f190231c43068dc68c270ebc9b2941b0c020234335866f15d23274597860982ee21b2300d365192d088e11185ada6ca3242111c3c32836482c5b78691092a4d1c34385c10b1a0ebc9b285630b5a175c33590a50c1222f4ada852b1cc63274597865f0f2615f411187e3108e2af46eb8c708baf157c64445ad875e4d942d6855f18f516b631790a487ef19b43dd85d71ae10f0e9b28c7885534d941548c80875f4d94154869119022624644855f19210aa69b285631921093636d88570de508d63008234810305d4040802082bf053c0af4235880605e471f4229836a0fdc2b341d38b2209f42b341c7818e0f220c2c6b9280104ae7818f3303d6403a083cda11aba07a46d840c7818e121c34a8265039e4d1c537812b10d21714083815a825704ac30984588257031c30981c7236d041e020803f2b5d031e243812b127a015c0638107241628b434b8df4820f031c2438463020e4a7c17d818501f6208c43289a1075e08d2083c0c7090e118c4ba8107030b0934114863d268d041e063812b127a015c083804703a606144328a2d10d5074e0e98107818e04ac49e80571f92204433c810683a704ac49e8057008e074c8da920a83a7121c2318614818f482c095893d00ae121c231822b03a60aa49aa863d21a23f240238435018e0f0c22541f59ec639540fa8ee0855304ac49e8057039a074c4bd8ae90c2616b44979065105104ae4578b6f1162489c09580ef01ca21a415488229163121c2318247049a18f49aa82650246004c0c5891e915f121c23188af048e093431e907d26aa099464682a4915f03bc07292508453091c126912d045121ae34b848726aa004c13248298c5a09643f3894a9047121c231822b104609940b4844a9047121c231863d1d623f223bfc77f0e150c164358305004d1dfe22984030ace079c411882907e6006c22c877f114b0d8c2c8477f90ae0a5c1ba8d8508ce0a1c91c875b0efe569c1e4489f8d3606bc33e467590ae1f0a31bc49305f619d407a846d0c6e386a44ac67b06c61a02147c28f12291f86233844b1c62018407887e089831f0c41e84c091230d3c2484289aa5647aa0e4c1c90511223e1a98490911b59342cd463988f6429a144c28906a618e2413c29b1fd51f8621c932c8407082c101478181f2153c97b959e8e9b15748a7832c878b146c02284d480030f143a6889f0f02000445288270fc1222e34786ab0d4522267c585c91efd00260048b7e910f0024a724881801222d2438c00925791ed600487b490bf00248d24857801221c23f3c0090fcd213e0048af6909b0024a4748458012542241ec00929a120a600490d8904b002449d4823801237ea40bc0091c2520360048a90900f0024559480580123082401c00915751ff60048c9a8af700242bd47f9801234da3fbc0091a551fce0048d348fe3002463747e580122cf23edc00919451f460048cde8f97002466b47c580122bca3d2c0091a091e860048c5a8f3f0024685479d801235423cdc0091aa51e5e0048b048f1700245c3477980122e523b8c00915b11dbe0048d108edb002467c4769801233ca3b2c009184d1d560048cbc8e9f002456347378012331239ac00919911cce0048cac8e5f0024667471f80122b3a38dc00915191c360048afc8e17002457d46f3801228d2377c00918611b6e0048c608d9300245bd46bf801230ea34dc00915451a660048c0e8d0b00245ed468380122f32340c009177919f60048b728cf7) (q (ReplayFast.packedGroup 6 0xd844e5847b05262b241b68a6b0a5632fc92688b70fa614cc59b801106c6429c33280210c3e30a41f980d30b2a165c7b7815f07ed14ce3378cbf238a18a42b58cba8a571f9c1498ac914b20d844e5836d14d608946688cc70cbe19aca0a801101ee398c8e2897704565404314857d0d121f8c9e1869d0a56234a149ca590fce079c149836318524ea49c843618fce14cc149866f14b20d846148d7727210d863f38a5906c216b4535429395920a4c59b455b99861f9c34786c10f7e18a4afe8cbb0ab632fa299c7e70d2214cc65f89891976158c66145338abe330a149ccc702ee21b4668423b80ee4b649b9419d833a0bec249829308ce08ec8c690590a6609448e98158892b0cb41b485f884a300a43f041fd8ada488423488772416125422a95d1123e28b4a9681fd04a21ca492c4455a41601cc5b7444d889a1ccc227865a889b113422a86628b87016414b40cf819e112a1c9d0cd072515e60d681b489d711fc112883905ee5332183c493060d137e16a8ea089734b2404f814f1d7512de3df803288af0bac38e42038126080a1d0c8e711d10a56050931a828f051c74d8c4e84fb21b4694424f85ea4f44176411f88ae305a019c0bd090a129421c827d0066108425c939502860a54354861f0c4a18a410b84eb02b2056c980811f0e3a206c1274033abfa00cc3548645041e08540b7427d890a129421c9365028609f426f93ab096e0e8433595fd27ce190432281df0a9a05bc2e143a18286121426f827d272a500c9b28ae9074202bc77b81df0ca90e8624284a50286137c13e843b017a4e5487294030742056c2bc812502164d948f28ae90cab1d0443243a1890a02f4252843b0286137c2bc827d08724d94050905907424d7c0ef93ae8743121425286a9087202f4317940b074258622f0c179185115e619e82df02b112de24284a50286137c9d5827d08724e5487284b726ca02bc77b815902b6077c092804b004e042c0b786452bf912de24284a50286137c9d5827d08724d9425b8579050619acafe802727ce191488f4579896e050c26984d10d7a1ae49af87912c3112de0a1848509be0f46050861484fb121487284b90ec6068a127c4fb096d06e68418b6c828712140a194030f7e4dbc34795fd28f5057e314886f015a057c0ac4143849e02f4127827d272a1214872878f0f1a15e42f0906507b6541c42b83c90caa06e47e781430e3a14743978fdb07a20962127c27d0af2178483287a70eaa0f6c20b89b50e6e093a3aad29f0af20faa343d5bd1e7515e62bc94c684fb586442b827d052d19c6336885687a31e5420a9345297648a428e86870b7506e6484934301ab06e416280d484fb19c413e841720ca122c3aa849d07a21cde39b870a8eab19c4119879504fa105420b9065272a195439787378ace4d242c846b182ee331a22bcc0d0eba2f72148c457052119c6b0c8670852b0a548e7804302b51a6e3ab91ea8ce309f420a824f849e0f221e8c2fb0ce200a4048913707a20dec8ef833e849f093c1f5c8fb0b2109f605e87bf253e164413e87c911f509f613e80bc870b1d641bf81dc84fb122c98c9065233610e423083e907d60aac19d8dc10d360a0c3df86b1070a166c397827d06be1d9213ec4051e763b5c13e817516451cbe1af88068df356f400146b18d623f847ce81508d371efc245919b08720fa4155869b0c9319242af85f88da3402c1688fdc8d37466c230835f0b211a0eade8f428ce3122c9d646558cee1a0434d865526921a12309c72f0eca196c01287548c03122c91e44ab86d21dba254c4ab09522cc20bcc17502f22d8a2faca6916a2345c06c8d228b43313c69c8d9f16ad000637c800083f307e47ae4435a0de29b2200c2c312b507060bb873680b3215c22c405380b2574402981ba8327119c19090a10639014e029805910ae08b424a84010326482c0e0846d01ea18040e788771d5e2f844f8419380a6016442b81930bea2ba20c9c5e12ba2064c21a4401886a014cae885e122c62ba42d0819310c2482c44c846d01ea07345f2419383261002300c6011131168602c885713e2014c42b83ef2ba2487a21ac05900a61db402c81c78abe0cb2029c05910ae27c407c8697092a071c02c95d10f6a2dbc09381230bc2014c3b888571bde08b439387290e421f84a6e8733004e226c84f879f0ce2184a0e3c1c720c25744200c3570b41071e07c80532ba2178438581938cce11443cc886d032622e40b887d506ae375c1b487f10d061044368419390da05d41ab819280a721bc02941038e9e100434d4059890e1a5cae8920b16de243402c8a4b12264f6c23084cc80b31784488891900b223fc0e3848720ce482c063859121d642e43fd83f325ce159c33381b50f3a1c2c43a817508b6040c9dc405996de048c9058697090e10d420a80a1122a3cfc02c491987a6157c3f94915801e2452488c9110b3524560518dbe92270f9475387b892230d4c486d5d1092123feae888fd869a124247dc35f0b3523d638b92a70e3907a67998e8903d23c0a477c7270aa123a673f88e709fa39e2473c5091289238e1c683e88db7215c36d48e19f32395c7df8f8291bb144c94548db9e2a3e3c0f98f6491ab18fc918482990522fc2465c467176d230e1dc8375085522d62d5918e91634a8404684d4828310ac0a0842c915f0fec5658ac090fb) (ReplayFast.packedGroup 6 0x12e616a90b0896b03340ab44b1889e41aa254c8f5087d07ce79a81f32085129e29089b9000d128e387870302ed126e00e8017027107de7388ef303ee4022235c0f122422c7221fc4c90a52001a21ac36106d22a5a203c0070e3a1322202c56b000d0ffe28e845687ef215c2b643e58ce219b42b643e185d21c721e6c6e922e10f2e93e927306790e860db879e849b0e8412643ab89b6001a1d0c34d0ff90d761ae859086c3079c2544323878a135c07b815a85531ddc54b811f1de909f60da870b07f2159a13ccfdf064109d613a884725522b6a13ac82915490216042800682070aa40818770847f149c1d0800684670f3c8f641c991021c2a0bbc52309f6001a09ec8f7000d045e2cf8dac81d70d8c420884320d21a2c23d81171b71035e49984231c9500962088928800f001c01285d714d9009621f80d719ea1efca69802481af0c8c2eb8007800e34642af8d1c800f10fc4b38cf52836035c11f8d29087e4ea40038b5281af10d421f866b0d1e1efc13a93631a522d4c06b8ae3094607249c593d5197634842588d2481af10fc3df8a6d1a3a2e7c06b93dd1b1233848a9893c81af2e7c21f936316a609d469487bf2c321df4536827d19761224405880101ae24b462480d301d6379ca3f40eb887e4d8c5a982751a52202c400892d01a629b406b8c49173e1efcb0c877d04fa32ec22f8279228d00961b28c48800f009400383aa804b312421f868f004a08fc68c8cf50f7e57f2003c233087e4dbc67a800702ee34940758eb71b5d001e67a847b1a320094624879504660da409e90a717f60d5c06983f319023a84003907884fb25743ff9069105e0f2c67091531a4a362468e4177887e1a34335941515c605dc67a93ed2bfa2d4c3e092a11a5218246904177887e19aca0a8ae306c208fc690843f27521e045a9873902ee09f21b0c3610757175c5cf4361887e4a846928689087e0d845a9868f089e261ca0d8ae31a5225040754361887e05844fb8cbb15c64a844808d2486470db453643158c7e568a0f6c1ed15d10b7e1ff8c9e85530aa420384050e650aa633d84030d090a2e0e0871b0e9e05ec3e241c1910e070432d41c98d1e18949ea40eb99c2175c0e480ea847f0d8c62440eb81d6422c24b801106c60d5c1b48c1b0c1e2ee20e4cce101d6125c0c681c90022104caec823f06ae2c9a11fcce112520d5c1b48bc483933384075879506da431c1b48a1f055653c44b080070e9210647e08d670b661cc404c828b23460c820c6d3a908dd03ae5cf847b01d6063457181c906ae0d8ca2e82a918924ea4aec8b3283932104834957d1a49063624b8997031a24041b6908b218e5764524418d86da27e2075cae308f60d8c3308dc91016210cabe853d06d2311c65b83f312522fda068c81b01a102a626995b109a1006607583d900f21a4c054818d0c364c3c00c418d8d2601e45258e1902d6076a09ecd2917b22d4a00cc13d07b201e424980a9031a43f40ed918d003207246b891c50cd60b7a00cc493027a02a41ec8079031a076c8c6816b045e007487e90ff23ca03ac349861b057e0b6416185af10360ccc89e8e312a5a17b41d183a10a4e0c540ad810b27aa4da4915823f0031063609e83d901d606342d78b6f103637142f683a10a4e1a4c25a8434862b124c225908f08d615b49ea82df8e820a7e99d8ae8831b1a4c1ec8489083637f430d9304827b02a4075869307b204f42448dfd0d82063411684b516de116440d8333059e371424e8baa831b0f642448dfd00f243fc0ed822f0392206c19991db0f6d04f605483d9084d02a607586930b5e0f6403c829f03560fcc105818d0c360afc210841f027a17b4882913d1036056429c81c9254235c44c480a88527293c52e8a63140e263c52340a982b238e405441c982b216da09ec3a10a4e3eec349813d282a4a846b888d50cde2e0c2f7877d19ea2d5423d8499153e2104345882f079a33720c6c693053e0eac88090e71c32108420f94790742235409ec769062a1b3c3e840eba4fa16bc09e852701d601e41ec912d031a0b0c16c843f0d1e35c40e481df1ff2108420f898727aa1a8c3bb84d10cde006467a8f77002217d20e4c5d70d8210d20c6c3d900f24bec1f293f3227a1a3c21f418789264f9209ec3d904160b7cae3919903be574497a40eb8b5e0f6427a83a105be1ec206dc5910137036c04d836b08b1036e2de859a813747a404d90e88183056c0ac80e71635026e42b84210136030404f8211042e02b438e859b01b65254253829b0b761ae43f384ef0391036e21080c1015a1c7441d809b1bd2459a060c09b0842056c07c864906a615bc2af85a28137534c210849b1076026c23082fb018203acadb8187064603c414d86b91c361e9c3d594c505f603c414d86b91c361aec073949510ae0634117801701224ef409e816901b647cc1f080a709f610fa0c6d05902b103ae17d8857063a0c7c07c83ef0052386c768928d17c2005c15f888c81830bec41d84b88137534c230906112d2026c42b8d771b3224d407a883b141218fc31e824702a205fc060849b08420854103890505fe468403b85f1104e3c8470087b8813725a46ad84610136015c924818d27fa107449e80eb24a62724013896b04321b1c2e8402180421f9c9b1802119a22cdc2ad8ac908ba331cae6921a8043334466387e714b2))))) (q (q (q (ReplayFast.packedGroup 6 0xfe67ae84ff1c950b7e1fd82df17be0fe45ea42df95960b7a2dbc71d06b916ce6808113172d11e676484fd1d89036e06d813b08f10d9629e86290a9614f4314809b06ca164202bc057127916c617082e7133516b61b5836d17e1168e20f801a873b0e740d340db86ca0db406d459786da29622cac36b17e1036e06d84528afb47fc270457b8162006a18ac31522e904ce09a813300e620d2271c86709c515de00584d48adf3dc41d38f8a8ad74a2cb0281588ac73d9472b81ef1e29158674384ff206506a60d48a8e8ab7392c7af81f11e15155e45d88ab11ae4372299c7bb119113e62c3803c89eb1c1cabb44778e9a1de221cc77f1ed50d9e7a6935d23a10d6e1a88d00823b1d6c838811e8037047400d87bf042e1aa400d41d39eee3aca08ec1d3023a006c105821704220fcc6b8920b0d1e56fc1ad8413160e2e5c5c88bb308ee429a1adc77713963b945838ba902f62e220e9c36706b6006c10b821111aa074c33586a30d1e006a1b3c36706b61c721b3c36706b6085c945835c86cf0d6c00d820b042e06221aecf7f1f1613e47b8435b815a047400d82171ae20d6c1ae8a0106d2281a1aeca6108f60fcc853836914510d6e00d82170d1e4f54144c36d19f615841b58bea84070da453041d3808a134433485b883131a3446a93590a05047600d8635042219bc82d8439220e085c07288d50405027e04f8a1d06a628ea04fc36b06b22f0a048c8891e21006e00d84170122024e22c859b06ce114a048c59b10ae006c20b80910f86454c00d40918036104c20b8453002236641ad401b842e166c00d8459015a215c048809b083a3f3c08e80930eee1f9c0e9879d08b614cc7ec4093823a006c22c8091083a026c056859b042e0a24049809f0e3a0d7204fc0ad2515024e10882170b76024c04f80ad05724bec96384850d724b8426981891f390d767e788531f9e13f47f882c51fa10a262cd8091013610747e7801b08b2215c3ab92c7015a1a6c8b3411d80361164056871d00361164105821701260474048841d0b36026c7e791668123109400d84590c56215c049809f015a166c105821108ce0d7404884b91a36549c14491668123166c315846708a600a41cb809111210d760ce82b886b70d6c2c8401b8036166c04d835c8037006c212408b89ea022a271c4f50af512fe27a84be89c313d4271408f89ea023a041c4f509c1001e04180068a8b158c003453d8aee001a282c505000d142628480068a77181c00345338bfe001a280c501000d13fe27f800689fb13f400344f989f2001a27bc4f7000d137626e8006879744341e54001858e0002281c61f0ebd13ae24788e2833306643024345883e0d1201ec6930079038e23680e286c30d8456a44c38b3a480a0c5c1e7239905fe0bf818a8023125c008426981e209a225ec2091169088e111805289571c0c2fd42a1802e0a821e2c6e307890f0e1e1805286f30de402943e587ca55aa201c0f10a750ff620183fd17a50fee1fd88af15350e9e281800686fb1e2c1be8380869f0da4342426f908a1e4c40b8499108209bc1be834f0e3e19843f2434f86e60d3a1bec80d0cc21e5a1a7c8410f2613ac25e80eb0e350cb63bc8733065a1f2c3b886630d16478219cc65f0cce196218bc85f100a0d3c3404311895619da16cc45d0f263ec442541f3963a126c0d041d98b964c2a080c2fb08c2121422540e18e56194206fcabf062101461be878922ba50e429881d88027004c06f870f10f607cc0ac84588027014407081010676004c82441f38de2014403e870f21da053635588b080271c3c939801325fe151429f810106660ce419d80df00a23074378870f03e6178c89e86450a7a053414e83171cd505361bb839d2815040600992ff01be518416c8051183a441438786f121ce053408083a70a7e220c2f184c30d2a33043288cb50539130e00983a7026a37cca30920f22090e9e3789461220a037c00992ff029a0404285870f24e6439c38783a71286470c2a885f30a5e3c721d3c07d018a224c09c41018cd6151c080414da1ce1c3c0a681d124e505360288c1d00264bfc06f910528c21c3c03e8027018a0534943927303e717942f483ce829b19ac080d20f08b1004e06f8051183a1c3c43d8101029a16940f983a7002507ce0a685a50202014460e91050986037c285946105b21bc4299833b06720ccc1ce829d0a7a060c0f98ae88a7b307403e802720b2033422c81e30ca107ce0b2919503e64042299c70f00fa014460e8101029a169487680df28c20b6443d90e7074e009c09c837b22fd0e9e06280cd0ca2078c0ad8458829b518416c870f10f6441428584c30a4d040688284c30a16518416c870f10f616c429340df8e1e21ec0a580df027651840288c1d0e1e01f4378814d018a009c1d381011c1e14cc915914121d914ce2c38589014e2692080c05128c2037c0a683a70a8e01f406281010aae2eea1d3c13b15d246c41d391a883c71c3c03e868d21d90536387887b1c71037e06f814d0a79037e387887b1c72053406f870f10f6052a06fd1050a16518416c870f10f6078c06f85328a7b518416c870f10f6392a299c6d31c8514ae0508095004d14a603692cf229a0772293c22103c62ba2235c04d08d6358a291c8c70a6a03340a844fb90c6395a277cf0d000d136e00780170171132616a905902ad) (ReplayFast.packedGroup 6 0x170c1a3805908b219d4a3d45c3868e116487485a58cea3e9a2c9c34700b250ca2b9c3ef1da115b60ad80f91c21159616185651c920b1472386e522da395a2b2c2c305a60b3479c86e522da3d522add46502b115363e694c1056d152e73082cd1f710bc6adb82f08a7351cc3d940dd8fe603742c844e38d262892120c24120fd102e38083ba87fb0d1c2e143ed86ce0ac21e5d55706cf011430a4053868e014c22c431d8daa0c721a3c56907a50c8e080874083df01fc2ad81ef10450c5e3a08fa28107138c04140cd819a031486e430d8dd2442a16fc22314890b5e3108592850b1e2c0bd8ba8848342ec12042618cea15ca100c1fd07da1c520fec71d038642f20e7d50f03860bba0ccc1cb2369063635281c30e3905fe055830c81f7067407d40fd8c7a31a207dc26d084903b60ad80ef02b2086c3f480770645038603b8176819f1a2c1e94093819e038202bc05700a6024a072c6970ca1024e063809300af015c06380d701ca3d1c29c40e580ae035c8308679018e0394142933f20b603b432e834681cb015c06b86410d2219e406384370876099c2388469268e099407280fd113a24c490e81cf0f8e150421183cb02ee09d438e94bb134e0fdc7b340e588d2015c35a84370d2209940b1819908e2099c21d80d70c82418433c80c70a9a5134305842304ea152a06bc0f711a221643f58e6302b610dc3a280410c75015e06380d700ae0634348866f0aca05fc883905b01de0394205820080af015c06bc0fb01ae15b48b581fc81f7098406bc0c70b5a195406b82df08b2289c06980c705a60b5c18b80fb0bfd0c5e16b82d31262108c49394c31e750b7e06b807f0caa031c07a80ef05be19bc4988423062e03bc49880e50cde1a4457484370486226c45e88c703e90c5e09b905a85bf574418b40d78caa2ba406b80f52ba20b7c18bc3170c7d0b7e07a91cf01de5744063866f126216942118e4b06ce0ff416f40d795d2031c22c86410cb211b44b280d714360b7a32cc4590c82031c1a387a30e82395232ac65520be431457480c70e8210b40c58f628cab031c049864980a6441c33786912c0e048c99f8437191a18ea2d2c6d504ce4acc626905a833344c42d281988a9b153c2a6852f2bce3c8c4a781768c83190403688eb266e441a320c691256609940358437266118fe063845280af014c7dd8056813f0da404f463d8cd64a1a31cc6fd0c6b1c740e187148a8f151c96f461ba04213dc81846119416285453086391501165e10691e313f90fde2cb8a6a86b7393427f8f6c86a33dcc27b8f8083871b8c36f81c306a20fdc2a795ab01a60d6c5ec83c886b71c4c2a283510dbe0fdc372959f18a60d3464884b706b50fde38983f686a31c4c29e81d78a8a29d20e1c7130a8a14f437081c303ae1164acd8a7683af1c4c20281d706a2215c3fc435183ae070c3898545080a1b84acd8d2e83af070c389854512ce215c30841c38e26151429e8a750e26151420286e50dbe34b4680959f06a102860ce84670052056c0ab8ec300d60bf40508ac30271028623380291d860bf40ad815700d6123c34783210c361f3c0eb81c3008a028405189cf0561186e23380291d860bf40ad815700d6067409c460f86c634320d6cb93035a3352304c6292c861482191c521047e1b8c191460792c619bc6bb92748c0b0d5c1bc45ff885a3a5a2fec68b273a20248a8455d918610b2280c5011ca5152e72585051eb5142e740850509fe40f480e9225205914062828f7089e719bc95641f99db607e47be44f19d1e412c27f95932071137e3dd85fc85930b245f84499827a47b424c44b1896213dc27f8e76896339f42829018855f139c279821b055e0e6224cce852076140481843f7880a151469640cf819e19421c0c411076d0df6516891f02150dc6348848d229209940e689848153142c8a180a909e10d261a4901f0a0a3a0a1a4c3a70a1239da1a2cf7b09ee3e22192d3012bda056a158cf7109ee3dfa012c4a10792095c01281ba84db114c1a4826d0692114c43882a181d6152c22c8345079210641b8832505421b6c15884de86e303ac2a5845910ae114c57080108693114c2a5845910ae0d2407543458ae6114c0758857068a0d265708011033a22921a2c0eb10ae114c0dd80f915c200441a2887084db0d2424840eb8ae61dfc1be844d06e20f2409d88572ba22b842c087c307a63dac21682ab1eb209b4229946d070203ac3864381a8da210c400838120d6257439a437d8efe0dc42b6819d06f90e061c0906b0f350df61fb87c31ed6104431543718efe0df4029837086fb12c41e484990f2a2b842ae877900120df22aec6670aba17ee1ab84908abb1dc42ae873320021e7a24cc453096211340048499108241a42fd885706e117ee57085fb070112c61e483f70ada2b8402985ff0ede1c341c084b10f3517fe0dd80250f690d261a485908bf71ff4386951b0f3517d624d91a08be714c4634457980a615e42c045e981a605c414381928baf4fb407a89b6859f175c42b8459059e0db43de84528bcb1b2c99291a68bc71ddc14581a30fce3bd22ebc7770516068c3f38ee48b9f173c47c81c2835306a456445d18a8a2bb22dec5bd0e15172e76781588b7b259c574402b85f6119c702802a81bf2afc06f8ab68b7310dc91d43fb8a7a15144fd427984f2153a154c1a30551)) (q (ReplayFast.packedGroup 6 0x37624083c9068e016425780dd0c2503061a38459001203ec060834708b200243818143057a156a060c087068e116406081190206058e33a8f6a8233030400487030e2e195c31540c18f6a0304004870309563b44831862a818310b4043c0090e060d1c22c8087095603040a182ab1da218acacf87f30abe1252060c0c10922026c26640c180120a440dd834701821162043c34708b20024938815b02c60024381811903861c541a38459010e122485a82e1122e05f46da86d32a3905f61a384591e2e0d1c02c87e701a606ac1e4805308b2550408783fd20fe0574456828520d2065412d847f0369058e00487030232070c38a8087068e116402c8489122e0b8485a92710432087c0b8862702b61f9c069829702bb0f2419c824082330d1c22c800901f749c4a5a8158810f002493881e700a60d1c02c80fb02320b0c0e182e105ba060c0e382ad036e09840e4927d1cca3c947e38fd503ca05740b18eef005a021c3ec87f5107a0e0c1db817d0b1a1dcc4c88fe8839303ec0c181b7038e124c08c81c3068e01640e482471e6d06de02981b706c61de41d087ca836f014c36486ef036e1e820e4c00924e2072474681c70926060c08c81c301f60d1c02c8246839300240c181c70926046417081c301f60d1c02c81c9048e404a0e4c053001204640e382ad030607940b1849303860b0c07d834700b207241128f07048f546429c873c839300240c181c724fa03ec004834700b2072481b4225870e00bc0f38347010e1f643ee911b106e267c1b1840c839354644c88830838f03ec0dd41838232070c07d81c70375046631580fb80121c0c1a3845900b20464170935d0c6e03ea08cc34708b20024938870300b2046417d8935092606740c194b524ae0afc9f0800b2986072427184c083932134029834708b2113400887790f961e7c0db927f1c89071e1a384590cea09da0c1c34708b216a40c1800902320ab41a38459033a0d1c22c893504d213240df8011038d060e004927104320464156834708b2067402c82690992060c2604119868e116400492710183014c0604009839204640048053068e116411288c500861b9423382470136419424490b924821c748b6871726660e5c97595d7012e48cc32281df1fa6112a123c009044a23140e48119068e11640ce87b4844b0464100822504da00241a3845903920464112871d0146118404b84b902861244029849b065e1bf47da42258232089404d846103920024029834708b2122485c845707fe10a428a80a3012e12e412386930b0e273c2f885ef21fa490c9b9424780a616f442781df1e1e346c12c4225823208040e4800905220f24029834708b20164188882508ba1ed4249819d065a09bc1a74201868e116402c846d01ea41844db41c983860d1c22c8009015e1c5437e86c303fa02ac175811900a6091c31881c9049a080411284ea849b014c42781df1e5243a43bf41198012014c1a3805908b20a4408c83eb038602bc38a81fd0d861bf40c2847b048f0d1c22c8e172bae19d208cc009023208043158347048e1162100c34708b2070c17580af04010466004829100a60d1c22c81190cea123c12981c305d602bc8b081fd2bae0932129c34708b2046433a82478286183424841198356091c129862b00120d1c22c81c305d602bc38a81fd02310a461a38459015617da129c1ab0376091e029834708b2050c24184a12a0e439424883c922a616042de8195048e12041a691730ec909361f4822586f614b20a8c30b17b100261a3845900b215940a8829d0012124412684630b360b9c2eb8247068e11649f6841b082a1e4c02985810b22159c0da82910fe6089417c847d110909362b2859b0792054400483fd08ba1e4c14e8553013612441f98053068e116420a841b0b02159c38581b50af20dcc4ae82530ffd091e1a380590499002614e81bb053a0d1c02c825702a20a741f98053093a091c1e4939d115a41a423b80530012429a123c6df068e116423680f505fe4bac12341c7838e1db214ec151053a117c173833d1b36118424ec2611f4d09de2498276867b0a747d3834708b2117c0e18151053a014c24986750286108424e849f060e1c542aa94eb067a017c82c937915d22194023815a8aab117c0e18151053a0d1c22c86750842127c18380590b261a4c3c285551c5605622c9c45f02a20a741a384590cea10840a18053109e077c789449f868e11640a180530e2228bc23dc631109e07240ef8f2c853b1b7c14e849f1d721d8214ec6df068e116402c849f14e21d8494680f9241e1c520a8c29d0dbe11ec0a8849f868e01640c2849e82a311ec1a3845902a20bb414e831914e2483c2f5449f868e01644c8830688f70d1c22c815105da0a7423d831902b511ee0dd834708b20544176829d00b243a40c288790bd622a49074151853a0d1c22c815111ae056a0a8c29d0dbe159424f889500a619f433d847b068e016433b845905fe0f246e48bd91016034c0a8810f1bbe17e217fc34700b2116446c82ff1239127e8748593053b0a74176845f8aca166a14ec34708b2117c9df829c889b1134029834708b2016433b867b109a1fdc342801104dd0a761a3845908be0a742b688790b4910e61a384590cea10e214ec6e5068e0a7422c445f8dca0d1c22c85c30bfe122424f845f053b4d0c14a829c8bff) (q (ReplayFast.packedGroup 6 0x4bec1418027020613e46f5410380a202bc04b92fb01462ba47e58283004e08bc0a18709098a424c1e08009045e16243478ae9079e567c906407d80121c2433594a111de09ca028c009011e2ba4335843f047e131c26281e30e1e49f403e8c1d0206046c98b858500a20cec915815325f5046e004866b0d5e09cc39385470aa1040e004927d03c6023c574866b2092152429f815519d641647d990e681eb2a1c5ec8adc811f0024574808f101d037e004868f0235023e004808f01ea037c7d08fad0dbe1a7485e913c811f002407a8ae90a6e04ec28e86230a2e16f407d80f913063dd472b8fa11f5a00c404791f90fb23ea486d86d9097d03d657486fd0c6a03ec37e86350b7a14740ac800915d203e407b80f301be1d1c249868f20b20cdc19d95fd28361e9c08180659306019206fc5bd15d2037c55e80f5277d046e249818c82330ea49e2410f8012056c0ac823f27aa10fc03b868d0a923ad482441038ece53ac1bf8473075a0e8c17641019b6e0d0207dc00902b6147428d86f281eb0d5c94e8ad3015e1512075cae901f2037a071c0090a9e56cc9c440dd83720082067c18b104103069d980088137067c004408780e23ad2036c53d080a29ca02cc5250279014e0a482c71e4d00964d38008802b4d8c004c06d002a00940f38053068e116404383c901d6050c24880090b0212041fe80590e6a3adca8d405987fa199c01295970f390026004817107fa021c43683c88013021c00483d30abe1fcca3885448013005401281e700120d1c02c81a30eee1f9c0e08f00810f01b42478015013600940f38053068e116402c846d01ea021c0a1892b263256bc24891d501c654849bf844501821e3c7d98fcb031e11ac0cc40c1868e016400a87e7004a079c02991b90c5a09647978353113e1a62043c06d002a00940f3834700b2116433a8ae1010e1ddc3f3862d04b2411a043c34708b2548404d406d802a00940f3834708b209f4036842702c501b60368015004a014c1e483fd0b024e7443688ad02ea41a43ed80cf22a101b600a802503ce122404d846100a60d1c22c822b01ea4fb4ad795210bca53f42618c68802b0054036802503ce10e200ac101002a030404d8467004a079c004834708b2016404380f519b6037407d82870822428c92281931d5e11041f7819709661ba404a8ec121ce040c2928fb52a2218b2081c02503ce0024319849881bb0d1c22c806d0ce9021e03683c90202030404d834700b2095c3da8bd90bd221b2036c48901ba0304029801501360d1c22c810300da094463480870135040e00a809b068e11640ad815900e60944043c313010d03761a3845920ca00942bc80dc8203026c1a3845901f203ec851844120ce026c1a3845901f203ec85194fb0202026c01281e70012014c1a384590cea38cc42781df1e65040604d834708b248e413640fb8182223c2cd40dd80123c4200ac34708b2037400a801d0136119c00684b904620bf4244839f2171037604d82fd068e116407390a30f6a030604d8347033a116204dc553068e1164060814301360f24012805300b20a5c2c083d30bfa06d204dc0c1068e116402c93ed0e82021e0048f96805f49f40bb40258e1600941a38459010e3d1c4fb802f00120d1c22c80590cea1f9c3bb904c810f00941a3845907360d1c02c8741005e169422c402f804a0d1c22c93ed15d247a41a38059004a11649f68ae90136356c3bb87e7062d009638583c900a62114043809b068e11642c88025028623f2012c09b004a10749fd8879005e166a012c0530b0206d423f809b0b220d1c02c8297109622b422e87930ace0dcc16c883909220bdc24281b50ace0dcc029858108fe026c2c8834700b20a5c42588ad20d211641e9855f0fe600943ce8e030236043c114951d0b3500960da856706e6026c2c8834700b20a5c42588b3105a117422c8009050623ec0558421004a0bd4156827b02fe116c3f3817b0729021e04380c1914a114a043c26d00a60f24043883d08a6205c1a38059214e0a5a043c453068e11640ce85fa805f00241a38059005e0aec15c86b9030a002c14c86d0805f00243e682b72a8e3fdc165900a804b00241a3845901560bca004c00901820b8416e8053004a021c08081df109e037407d85bd04fa3c6c1718e45005e0d1c244931907921c0c31a849705860ff40a88103102a206441587df06de022c19480552201040e846827e82030024381863501f6037401280c105c60b840438053068e01642449319059e18642bf8897055a040c1ef81db21fa08bca38810115d21d0413e81f6820703040e180fb0912009400487030c6a021c06e82e1068e4c6416786190afe225c13b869300b244949c984090f0a1ab48de9225119a515c2dd85b52b4a4fdc32183230e59037606e80fb8012030417080870871037643c80c0804b037483280dd01820024155834708b201641308025247206ea06ec0c100120aac06e81bb0182002416e820101ba0a8406040dd818253641fe80c100120aac24887030c6a24ac1e4808700a6160424080dd01f618642de886d02ea1cd4198939c81f7002438186350a2221fc06082dd05c60b0c043834700b2068c14587e70eee390477d8ef902ba3bb402e878281bb0d1c02c849100121c0c31a80c105c60b8404380dd0bc6068c14587e70eee390477f81fb0545) (ReplayFast.packedGroup 6 0x6440e9851509ce1c0492981db0196007c0ca824102fa190c0688e6709561b942f68717083e41541468287137a507c147914b060a1eb41ce40d1836a06542e981d304fa0a8c0c884e70e02494c065801f040e439c15f8493083e0b5c0af8111137a17b4831810906020344a31420783a6064428a820701960812103c1d30322145428687011026065406581e7227239547b98f531f1a3e8c02d85e6840b152c16982c51cd1051e190814683a706440e7c7010c6906460ed80cb032a06d415c82410bde04f4087962703220f1497f81c506ce012c6ff814b042906460ca8191039e51d40e185a30a42101a0e7c1b5032a0ae42f7817d24a6032c2cc81050d6614820c8c195036a064415c85f1040a129c0e2c6e3029903666968d4901b22d720dfc10f046242b2082c1b50c6a07f47fa40cb832a09040be813d021e07140e983ef0c6a04140658206820b06540be8241027a043c0e9829303b6071413483ef0c6a148436f84a906aa00ec3a0860305720a8c00f821f042206fc0ca81b50da6100c0238245063204140e7956928a2439a108c15b02960a020e9c24103b607141348171032a10fc108820503a60a260ca829683a70654120810f03a615bc16b828883a706d40ca843f01ea090409e801f141621b454041c5838a06540be81db0482043c01d41c5838a0654120810f03b60c340da80f5003e043c09e81db03a62d8c6988d4f01b229e2149c3ef1da202c431a41c5832a086c11081c50526076c120912306ce043ca8a813d003e1d0437481db1be64bfc15784611d5d0abe1f9813f0c210a4e0ca822107e6086c00c81cb038a06fc15c81b513b60904087813d0ca6076c00f843f0dbe180c16d874107de1c5c39d871511da108420f82e70d9617b41839463086e11d475780d305aa04d471c81350526074cac1832f1655081e120813d036a065413e82070e8109a60279122840f06542bd820705e6387c3d38241027a076c00f83f302fe3ecc90587850f5210941708269008e0aba170c425027a190c1f981a7224610fc36f876705c20c1c2f2849b06360564157c14b0c21085674d8a36830321bc06281588197081c0da8215057217c427392d90302064420e82410c860bcc10887a907320abc8d080cb02b2306207ec0fd1ede13dc7be434f823603d2066c08f077500260668008869b137c00440a981520022050c0a100110d1e303800881af035c004433d89e6002219cc60900110c5618a8008866f155c00443319d4a0022196c4330011047608e8008826704cc00443238a66002218bc80f0011078e0f180088623182c004430b8a5200220c4c18900110bfe455800885fb19fc00442f992ce002200fc01f00110bde25b800882bf057c00440338066002217ad63700110bce281800885db200c00442dda7ce002216cc85b00110b3e3798008829b053400442cb9dee002215dc6bf00110ae646a8008855b222c00442a38f4a0022124c24900110a869c58008853b0ebc00442978d820022148d0a500110a2e2ed8008850b4ae4004427f92620022011c023001109f69ea8008811b0234004427ba642002213bc6cd001109beb0c800884db58c40044267abfa0022130d62f0011096e472800884b34dbc0044257906a0022129ca0f001109365e48008848f50840044241a82a0022114d41b001108969fa8008843b4d040044201a6be00220fdcd71001107de8e2800883cb4a8c00441dba54200220e4d2010011071e1338008838346ac00441bb8ef600220dcd147001106de86e8008836b1a3400441a98d3a00220cfc617001106663128008832f188c00441958c3e00220c9c61d0011063e3348008831718a400441878f7600220c1c691001105fe3df800882fb1aa4004417b8d4e00220b1c6a300110576350800882ab1a7c00441538cde002209ec66d0011043e335800881eb002407a93d5015a043c7be8987064a13dc7b7410f801203d49ea80ad0012261c19280fd89fa0e9c7b640f59f7e00249ea80ad130e0c942b740eb843a086c055801a814f13f47bf408f8b3a0fba02fc7230a4501462e8800915d2182c57c800915d2203c0048ae90c4601442de941b15fe48349d480f9014206a2028c00915d2023c7cc860b00ca3dfc02885bd0cd6046cafe87ad0f4e00142e68f1103be0de445e88c7014d01460048ae90c1616f40478f9900be014408d95fd0f4e00140328f7f0b9a3c440ef95d106f203ac053d20f2539019646e8063814e0562028c00900be2ba404785bd06e23e7c02880eb01f9017e0048ae9011e16f40879389015e03e403240518012023c5748f990c16017c00b8eb506f6122c2de802900a219ac34e87a707e20fa40b5865100c602bc907854102ed018e216909100c90146004808f15d219ac028861d0b7a49f409e81530d3a3e6401487090f4e00147bf806306e205542e68f1100f20f7c1f183d9237207747b18e6302d6516c3a5941b120e0aac19d844b019e055c23380d313062a541b180f482ab16f456b886b06d210ba031c00915d2023c028861d24fa054c7bf8f990f4e001438480290d3a16f43358063243e055c02f80f90a8619440b58f110b9a183c5584153811e3e7a0a8c0cf085a403209ec08f1f321c2440d81592a824b1a08dc68f0011014604780511f31040e0c3800880a3014404b80af0146023c57487091f96)))) (q (q (ReplayFast.packedGroup 6 0x98c142c3672891071611f8521009e0712084c109008e0604085427f97fa49ca126c18b032a0934ac9850084cb09942af857114e9099653985691a59073624681cd04c909ae2c5922a8487121c0ef4209a7ae056a0a5c57f033e063c0da8f871ef202da083c085035205541438193031652340839312823f023c38b40e39b062154135407580ea04c2061c0850c5d012e025811b091e030c2ef926d09ea1ee2061c243250a01e67bf84ff1ca5012e1219285010a01e402582dd224e0c62025c0790bb2177c0ca81b500960a941219285010a047c268907b037e07540a580c301c642a409f40e3854a090c942808525ee0a1410e80e3097a0eda0a5c155044a1dd208fc15500f206541219285010a479411691fb063214fca9d40e38eee29ac2b040c384ea0fe203cc04b054a090c942808525ee01e4903907b0dda18bc7fc820f0296030c97d8390818708a486f8dc480f30214317804b04864a1404292f7041e08241db807909a24f1426a80e30d720abc08f4079810a090c97b8209041e0edc0618079250a002c7fc827f0a7e093408f8e5f25f6412208fc229023e158213fc4cf1c02047688b8b6e8187090c042810f02aa13442678ff90d7a1ae41f340798096090c04280c300f2247caf940c3a0f63fe41168183114d01e6114820f010a090c97b8209076e01e4025928501861af437491870aa2134408d88a31ff1030e08f84d5001e002c7fc822d03061944a97856080f34a1404292f715e2397c03c82bf0d8a1ae48c384d50ca2060c7fc404b854a090c04282d500964c04256854109aa1af48c3811d018609fa157c8f11cbd030e04284d5250a4bdc1168447087a1bd40ef80c32aba01e41078e5f023e375208ec08509aa4bdc0ca91fb088e10f44d486f501860ee403c8429080204746ea42a584864a14042815b0096135435e91872602056403986f504ff046c9154243a67a0ac2066c1af142502160cb853d048603340cb81990a8a288c04289fa848703340cb871d033202ec729422782361942109d03509fe3a22066c197044e090c06682db02ae00a44ec8212848700a40668197044e066438e824307da324a121c2db029e27640bb4227832e067c2b540cd833e065c2b580cc844305640ab807123f903360cb871d0562065c066819906ce324c88e818f05b6167c26986bb055e4cbc32842138e3a0ac20d9c1b306b5051e2a7814683eb0d9c26a40bd82fe02f2000c19903160d9c9e2907b25ee084c1db80008367141427b8e4e834b00cc0ac92db00660f2c0d284f706b506961e5835b0a0a393a000c03300020c620b2c4192821000604980330002186c9489048800300cc22b81fd0c7218d438e83e105c63e94a2580ab0c5e1704808904f1fca00047fe4093878a3e5a016c13b0a2200b2019c197031600cc0d181530126046c0bd40938066062c0cb81a5034606cc0ad85c502ca059c12180f702a637440d4817f03ea109c247809283eb062c0cb8033034606cc0ad80f702b237440d481a50b8a059c0a98651177e0a1c0c98047054a158a019c2870366056c1108033032e08a43bb81b31ba2064c0c5815903ea2194062842d084e54340398227004e0f5c13f838502d609ec0aa81a90ca21ee43938eb5177e1d9c9158176806706cc0c9818b02fe0f0c43280330b95088607880ef0366064c0c5822107860b9a110c19704521ddc0d98193031608847828a5906ae0de4173d1e310c90a1e0c5805084430d841b185e0836714747cb402d9f0206cc0b8802d044207d4173856c84430c642b6805105ce062c11040899c2222ec2a7402d805a14dc044831900a2062c18b40898fb2436c18c83550a2e3dcc6c18f44805b017401681710632022c143808883673e0402e802d02e20c641958ae90366022c143c86503ea0b342d78f5283670c6457483550a2e064c0b887d90fae446c40e815b02b23dcc43281f50b5e3d4c7d082cd1b022efc9098329077a3b3c0c1825d117a054c0aa837d061253540d98775084e0a1c7a2435582e24cea195c319031621bc29086e300960ab218cc31909fe395218cc3191f01045e0258ebd2aae045c915432183520f2c0ad83670b3e48ac75e431f86323a1427f90308633073c7cb4305909205ca126c1950332093427686b90aed02a6038804501510b6e0d4809a858b065410340fd8236099a053c2c505b64a2c07e80a701fa3e2a180c451089e2da207ec0fd058a0c5c5e342e198ea0da45e542db858a03f40da81db04fa57b216bc2d70a1213f473e42d79d0613fc81742c581fa056c16a82c5047e18e4285850909fa39ea16ac18f021e4c0207ec56f081603f2162c163036a15aa157c22b087a112437a831f2b09026e0be8199032e080404d41e980fe07a2054c32b01510a4e2c1862e851f083432891fb02d60a3618588690a590a066bc885d0082073624681cd11e5081e2b582b0819b01b40668211040e0ac2134c8c7096a50d2066c0cd00d909160c781f6842b192c9a5846483db03ac0f6421186ce47b2103c08f0c69074e0da818f1f2504160ca8105040e064426c81d2832303d40c880b103b6081eaf6810f0481074e0ca835c832303d40ca80b10ade0654082c2b9020903d606580f5032214547c0419181963e5a07ac19501ea16dc7df856e81eb076c1e281b5032a03d47bf8111808a01c428780b681a3) (ReplayFast.packedGroup 6 0x147c0c992891f320cec3d3800305a2403a04cc2c3013e004c15880438086146c1e280bb010a029a021c04301320f04055834124e21c0c245834281571b540db864706121c7204cc6df20ea153c04c871d0dbe41d428e82fd012e05fc11c4099807e0c2401e404380860bec04c86df20c603fcacf89ad2a09026602183c1117e20fc17d90bf068210dc18e404380861b9404c82730dfa1c0c1a086d526e201ac07d803c814b046c999409f80220b0c05e85ad0405024e1aa92f680e300248364053829201c402982c71fe617247f840719fae3f442e48f1e803f21f42154013803e004c04980710a2609f40f1916680e3004c038819324fa5932038c01f002609f40f1964c803f024c38082c30e2e144428686df20ea09f2009c2c300e2024c04f801f00262792038c2c30126027c03880a50d72139427492e90156235c35b81b70c9614c4056843f0002010c059933526725304148837702de37e41eb81de815b1c3c28989e481574ba4087854f20ea0bfc6d6804902c61fb4298829b05320134013839710a205bc1eb82430855029616180930132027c038810f04e61bac2a7907505fe35bc3278163009a144c0c990ed24e6029493e80ab021a277c95540ab8dd6153c1618d6f26c20e940ac80aa814b024c161809f0132029413940ab818255d2052c2c30dd602643a590488133043c04c409f821e1c0428686e504e60266297905311ae06da038c09305860294038809f01f2026405f850f059d027e1518336813301c400880a501260b0c07c82790e621c3c15b82a3013101c6052809f0126136408782c3015601c4287951301ea070493e8087008e0d0400481308157029421f8013056d02960528092813f024c04f80a58a26064c93e82b6813f02f4161827d0546078c15b8099866e01c4287828b2a25024e88281cf0586024c4f28071008600f2049c1cf064d024602680c280b702ec0a5810480b309bc11c40478586027a00fc071003d00f605c8011016d007e088850f008a004405c400184160002008c04d069e0564053886f003e08fc21f8b1106aa09fc0c082b9017a011c0fb810f25fe549402c805b0122365c01e927d0fde00441644091809a02f40fb810f00b20d3c00f843f06aa4bfc053886f047e37cc0af842528ce0594824405b817a01340fb810f00b20d3c00f843f06aa4bfc053886f162206040ac823f00ee009c0af8019037a2f5a02cc04d014e21bc1a78159003e08fc21f8b1106aa09fc0c0810b2a4a4bfc6f9823a808f01340fd401f809a0914026801f01d60d3c05380ed10de011c18b8108808f0164026834f014e007c075886f008e056407c96431961016602680a710de007c0758047069e03b40c0817d02b2057c05e8fbb0622032c17981c501a2042c3c787a700ee04e42d88424803f01341a780a7030205640af886f017a1b4c00c8059081e090406581cb003e03444e48653027a10941b382950eee0b0c0488a591d163f9c82290271ffe3c1402d86dd0a0d02463bb804d02be0fcc053886f01a63e8c4e588cf01b901660268059012207ec1ae4091809a0d3c0ac80a710de024404983e51be60ce2049c04d02be0244209824700b2029c437834f02b21b4c0fb810f04c615cc7fc811526e632c43728bf281230164026834f02b201cc0af80a7030202f421281bd004e0d9c19c4059809a029c437834f02b20c5cb218ee6809b01640c5871d03860244107804d0332024c97b824e8127062c026829c812301640c586350e061c740e18639009a066404880df241604d4055409183ea0a7202cc18b052e01361068092800f000405e8099058601340c5871d1ca6001c101404d817a02641618001043e086c04883a525d64c0ca4a804d084a0164052927d13c9029605e846f04b6069c00e84f8812302640488001043e0b0c05e82b905e6405c3c7842524ae0344b2640918002026405e8997014a593493e8090814b026416180a50e0248941518ed105fe0992052c09905861c7405e89970002076492086e30a41026600080b1013208640528229031606643bb80ad1cb2093427f8f848133062c04c40b1817a11bc000821f043607ec1f981710c2202f41b68bf1172e2d246808d1308320fd49bb8de0814b02f420f80a4815b02f41fb4099853a093490880788003000405e8099016202b40c4c36906d62982056c0bd014b2fc41b68a268133026426c8191251502660498189013207f41b74099817a0004049818903b2265a049c001241603f40ca8199031606a40aa928b01260ac438e8635014a02643629233015a43548bb9312815b062c00081952516024c158871d05c618e4055c34103160cbc1b285451481024e0cc83cd012500061a78217015a02ac38e8001058903f6103817d031603f4036420785120d3c05680ab042e1c740008206851306540c882a109b23f0a05ec28901790a760d981cf0a010a5e126807885130a5c20b828905390a5e17c82f7052e062c036435d86ba1b841aa877286df4a2c277435d8d7a52020e4c1c904dd0d6e848823886ab063c0cc81f682bf057c0534347821e0b72195c34712790a4e2c3829283a757b40cf81d28613147413e42e79d4e056216ac62f014d0afe6f9819724590abe0859585225d09fe0a980f7011a09fa152c25304f610acab442779c3a448c6f5426390de062c1a7818104ee)) (q (ReplayFast.packedGroup 6 0x1ae37e8e8e80b301ac02c81cf0961016602c804d0ba23c6402c9211069501ae2828059009a40940358ae9228607a2035c505204a084c02c82ed1c5e084c0da85d5079e0c7a02cc2d70692016403585091d1101ae16b834920820166ac981b504020574087913a8097265c023c0bd0b7900e603580e0804b1674301401f803e0ac404883d1009a18bc16d859f1b9e08cc7cb401f809a01e42cb8f11132e15141fd81af174d005e04d82d480270cec58d400d860a484a004c009002e004c01c823f094e1b8c012809f0586046c7d78717001a1b0c00f403985861c7400b8013001208fa012c017021e0cb200bc0130012005c0bb809f004a064c01c82c3010a011c0e4848320ca26a408781a32be2118c10e8167094a15040d48650808f002400b8039008e012c8e8805907b609ba02cc0250326072401c404b80720b0c04280250326131445d949511be1dcc1da81c8808f002400b89e48073009404f82c3001a10b4215803900520b0c1ad8046807b060c0e640398586005c004815b02b2152407c88bb058659347539048804b005c004801300f1005e02582c3010a002404f80390e3a064c17c800d085a10ac012805902c201ec00b803d0dbe49040418a0d091a0224087815b02b205ec07485430272126c083408983520352041d1870106060c2e54083821e1944463815a80fb046ca9e407b813e0b0c38e82f9001a0164215803900120f6c25183d51da241d417387b880b30164161871d05f2027c006842b0096002424780a50dbe08141ed800480b30b0c38e82f9013e0034216842b06ea00e4012877d0236123c95f87b9106608e2025c2c30dca1c748b684ab00120164025898b001a38441a9836b136a4efc522405985861b9438e916d095600e400488d700b2056c0db85310d6e002403d8017008d01ee4da8133027e0d4c52240598586235c37287170dfe0164004815a80971b94004809f05861adc18c85170a9e45b4708830f0372050201ec013001205dc01280170586011c9318089040900963278d6105fd005e161809f001a10ac0048013085a005c2a782c309160dd484781771c22081200bc09f05860034215848b0012004c0bb86df0149003601e800900260b0c006804b002e0ad41598029004a12ac768890e804b0b0c012404b8012004c161804b0e120acc01480250586012c75c84ab121d00960bb909323a1005e24582b71e9a0e3c19f86e50dfe2332006c03d0012027c161807b002e0adc7a686e50e2e1b0c006837509d5003616180cf0019005e01e80090026009404f82c300fa369c36f9477002e002c04186e3008e0694253408386ea51d4aac8469034101f603d8009002605dc03e815b008d01f62a4904880f70024009802505863ebc0258f210236064c7e5916d00fa005c0bb812f04d5012e16182b726123d3201ec2c3013e09d40048189001a00240098025013e0b0c7d7803d1d7245b428b80332b561b843728f212ad251d47758f4d291a0cec9de403d8012004c161817723a20adc26288bb01f201f2006ce7305a60b348068fc509563fb2004c10f013e0b0c006803d01764bd40049103011a0c2c460403d801a060c00482c3013e004c08781c1007a064c051804b003a08dc6f4920b00e2089421540718586043c0e081930146012c0b481830502146428e87cd00ce1b5407c81c7270a09c2033c22d02ae153c12e825e80970a346d9403d89b61c740258db3008a0ac2006c317001a00240878225008d003617c82c3013e002401e800d0a32010c07c8082808717cc0db400d8122003201ec10f036a058c1618d5f00860b0c042819300260ac497b8067008a00f2033c06f22cd010e0da827c801b029c05d4009801a0be400480450586027c0218067192601c4ae1868280e3011426d80a7007a324c8ce9059010a481c07b85b9271e4bdc2ae40678012146418b400d80120114161809f017621cc9b884c507820d02004c10f044a019c04c80130586027c021851f0326043c00490750a9e00fc36a933704c221cc1a0807b001a18043d3817a801b10ac13a89970b5a26fc79540098586027c021800d00ce02ac03586d5001201d403881ff047102ae04f82c30086003403a80670b720d04055842b06ea02b4059890b0dce0f02056c2c3013e0264021800d015610ac1a08075021e01ec0cd87a70f5e05ea055c00d06820b0c04f80430f9a1bac1e04075858610b42a6400d8aea0b0c04f8067001a01d4161809f0132004c021851f00ce01bc21681932a261be203ac06f0b7e544c03a83b72baa1b9cb1e92e31c6901d61ad842a801b0b0c04f806700de4cdc0db864710e600342df9513008601d419980ab015a10ac15a82c0815b0edc90b838a81570b0c04f842d019e1a1a033c2f90132004c161809f0086147c0c995d100ce0da413a842b03be01447958b8b0359019e161809900520a0c99c80a30916050c1bd806704be498c041c36906be30f2033c2c3013e010c8b3809900260b0c04f80430a3e02ac0c986d50006019c94495bc80cf026400982c3013e010c28f80ab03261b5400180f701f20a0c99c837b0286122c01480a3021e14dc08183350896046c1a683c104f611cc1c180ad0a860a3c09d8f11000a3dfc03386f701061564754835f01c502b61618da3078e56f2055c09900260b0c04f80430156040c19d81568157) (q (ReplayFast.packedGroup 6 0x37cc374814d004e04e457482f70b1e43bc01281ef05e2108a016c07f02b2003c0ad80c500060afc01c8139002e064c0bb806521de040a012c48b1345004e03f815b0006005c009802503260afc017402582b6005c11f843f162249f4374814c8027004402880030dbe01fc0ad8159018a003c009801f2972158a00fc07f02b605640628003001e005c008809d0032064c15f81df003e128c93e82ab1da205da00fc00300fe006400f810f02b6231c008815900e6003c00b819303ba05ac0148226803f056c00c82bf002e064c0ac80c5001e0274369801f00ca00940bb401f801e00440ef848b23c60cfc85f843b01820aba00cc15902b60314007809d0da6005c00f8311011a076c293813d1be6006421f86030ec21d0200fc159001e01cc00b801123c6007ca244003805a000c7c6402d807a00fc01681f11e2500b60168e54807b00b401f800302b60564369933a806700649448a7a805b005c01685151f2d00b601680330ab23e02019c017015e000c0be817f18160da4680402d9d5a3e5c00b85150a36053c0518097015e000c0078147118a016493c85f52109000e7cb8fa1002e147472a80170a3a05640ad80c5001e004c00b851d02b6056428b8511050e04ec7b98f531f0200b401882cd00d23b8404586d30fae000c789401d8d0600648b3400f801e09b40bf86050446007407c8b18803b005c007801d007a09b40bf920b0622004422a81e102d208a4ae88a4b026e0a4402280570492056c07d920f0a3209d4215854f00ce403403882a90762455200ec01701464c9a007c3c3001e04f400e81550002056c02d803d01e21d04007801d02aa00040ad805b007a01240ac920b0da6005c008803300ba4f5c1c083dd0549017600e801700b6003c124813d02aa00040ac803d06ce064ca95927302ee589c129405b801e00740aa800102b2056c905825d024e048c00b81930022015cae8822d06fa07840b4805b00660aec128405b8e4a4a4a00ed20b003a0044ae8801704922dbc091805b015e028c13a842b03aa173c382851f09ae0c34790901080b72dbc0ad86d3001e04f40ad805b0b9e32ac3a08011053d007600b8861007a51340518284801f070400b800f00ba00ca007c05f001e00f400e8017011a240c29a872724b1017e00b808d0492004402f822908aa482c5b7811d03c2048c4348acd07ba1e1c99c86bb0ee6082202fc017011a0704ae88249030608b40088455241603948c3876b03c1017600b808d049209a42ce822d042a039202bc183002e054c0f280d70c92015c07780af02b2049c43492ad0f8e017c019405b894e005c124829106ce32c202ccc411176129a029c6fb0af9012e02e801702764c449094045850e005a01fc01100a1000e8b4881d0df6000a01dc2bf047d007e37482ac8037005c0cb801102b2006c00e938f02ae039c0648231000206a40aa80af0ca21d4c2c586bd0d961d4499a873f006654e43dc401b82ae056401f810b002e4ce40cb80af0002006c46b826900760c4c18d801f02b205fc000401f845e005c0ac80010352055428e80af00220504328816d0766054200dc159002e147482440178036007c00b8095251e44547cc4017802e140400d92db02b1006e02286350036023c00b83508037011431c8017003613dc7ba401b808a006c0ad807f0c72238200dc0a701e603a408780450c6a18e4008801f0036012c04a852b24660a4c32885431f41007e38e801e8097005c0d94045802e0ac200fc01700220ac4110931f1f31005e02580a7002e02141924017802e012c10840178632029c029859f033e063c02580170036000402280a9012a05fc2698389003e1aec3288acd16dd014e192804b802e006c05383670096193408c8f968097005c00d85dd1f2d006e0538011036a0b6c16a401787961c7400b83d11d79005e05382db002e110c0c64017814e0b6c31c859f037e18d4006819f022e005c00084f0802f029c31c871d03fa0c840ab80951b8a037c09c400d8bba023a000c00102f9000e00682a6800326ac0008017000613dc00d90348007012c00190248097000c31c9028802f00442ef8016803712ec0be851d068900360d884e0800300040e78f9e80030d1402c80010007000c0da820104ce57b2001c011002d000602c80fd0002016400d804501760efc05a92b100de000c1758053001a012c8a1834724ed012e02c801b00020efc02292b1016a01bc05d800305d6014c0068315009601b2029c0590176000c1758045016a0efc903831500b624f2006d035209a3b347fd8fe31e0605cc37d92c48007016402280b500de02ec000800304020f14177400380a6016402280b500de4ac41df800100363c64001817d23de24f41fd81b1035e00347518efd1de20eac26e88a0801b07ac8029015001a3fba029c059008a01ac0e98ae91d7a450c029893c80d7043c16e804b809624f498a805b87f6014e29d90408097016402292b1077e043c78c9211062a057449e818300a601aa000c059008a4bdc0c782010002012c03c80bb077e16ac49e82e900b5000600082e5017501e6025805901760ba409583fa80b701649588f1902ba11e40c18053828a151406683fa809703f402c401b808a0b0c08880bb003602dc0f3804d00de016c38e804b0126014a035cecb0b923b1a02cc0591d1201ac02c86351d11) (ReplayFast.packedGroup 6 0x1801100022e5c05e8a9321c20022000c2290022002c0018009000a000468080bd15d900165a480bd151d000600280010d16044c00180090022003456d8d13000e06ac75b8254801b000c004804680170044002800101b6000c00a85b3001611c401181871245002e001800915b5000e006811b000a02f4063825705ea011c00190650016003c0dd80130ad2330a009c0050eee05e477280dd0ad2364a007c001000a0bd4023800320ca513449e80c70a8a14ec6a48b5d198602046cf8c0b29b2314a005c11b2392068c020804f03760a72001c04705ea031c007800b017a068c001817902fe3ba2007c11b000a06ec29e40038eee02f40d18b3719a2329401086670005003600280110ad23402004c005001e002483084cb002a0026007801100120be40028b491a26367c61e4009800a004412c85b3172e0d6463c8595000200445a48d13001e079c014800d195e00244ae81db0ffe4e5c4cb400f800a00440078cfb002a09642d0401186da0012007c005001e00541b685a6801f001429b855f01b1002e0bf8120800b000453a80010496046c13e8001000a002c191823c80170004005800f146e001424b822d009a27fc540801114f210c4526836906ae289c00682de80230004540800b001e28dc8308a0b009a27fc00280850002125c5ec886d01a605d4526835721960b7a007c3630009002e000804d000a27fc50a800f0326065c53e8a792afa08d44058a4d1002492c505822b06c60da451b8a27001a0d5c005400f8002075a002c2f900090036249802a80170004522400983460d843bb8a591dc900160008a6080073b941c986b0800300147cc801700160024002800100061b7c080814f01f6047a005c0050016395a004c0050016005c0578e56800b004c00180170e42001400680af001200b43b3831704524d2a006c013000a000400580030052005c00887491d72394c7bf8f9f012e05fc007836906be00340ab8eab11ae15648b38683186e4c1c216400d801e000c00b8eb91f3e05fc0058e530146025c000849300520044092833b22ce01d40069546801f004c0028003002e3ae40058e530146025c7bf811b037600042498229065200a460585590abe3aac60181250676053c18b8f511d320f346c08f71103e00dc86d84bf006a1b5c7a190c327460036030825e8013056c01d8176800b021c03140018006005c0048019015e1b7c92080050022014428e82b9012e51dc28a851b001a0004009800f003635e476781df03ba07e41988157065e0dec46b83e9086e120c93780c105c210d42e38edc8037004400180170012006402880af0a3a003400088da8033000c0048f99001b005c007921f023608a40c2808f037609f407c83cd00850026005800302b2056c00e80771cae1c6401d8038800300240bf800b00023972004c22900360ae400480130006005c008842b077a006400e801f010e1c6490f851f0236003200fc00900360044216842b077a006419e801f02ae034c012807d25060cba012cbd117b22c2200fc00f00260fcc004801b002210b421583bd00320cf400f80251d6a43bc03e4025801e00440098ecf02fa07643d38f831e2a17247c7401f97962fb46038b7106021204556401d801e056495b815a8033002c001801700aa025c0ac8e510032204403b8e431c92393c2e480528037002c001800f003605640ad80c5057e04e401c8eb91cad006e0088017032e00240018029079a147400d8725028245547cc401b801e302c021855f180500260018011003a10ac216801f0012235c05095468013005c00f8097067a167428e81970026000c007801122ce460415e86c50d721b0ca9580090e86232c0f9801a803f002c001800f02b2056c06288d71636007a00ec59d0026000c00b811b062e06ec0b1801d0ae609da00fd34d1c9100763628009011d004e00b8193036a0b640ed83110006003c0088013003a056400c81f303d90076001801703260ae4057801d03261b7c28a92412135007600b801300060c44047921f1f31004e0018017011a04f4188934b0e8200445748193036a0b640ed82f700260064057830d003e19cc30186eb033a0074096401f802e000c0c98013003202bc188808f012e023409e8741014613240e892c70ec1004e00b808d027a0c44001874105ee004457482cb032629ec3d3801303da472c057803329de10aa009c0170326076c001808d027a0c443a08011036a0b640ce81a28017000c0078017002201fc0ac815b003e004c01286df001606d40c98311011a076c16c81ed027a4a540f9928d0ec1002e012807f02b2590c001802702521c640ad800b057e3dd40188017032e00440288013003e003c7c184fb1e2a3d540f982cd009606c4195400b8006009403f8159004e002cb2186df055a129a013c02500fe000c36f8013003e005c013802f28920d9c156402f82b2003c0ad80c5027200bc016c15b057e1b7c4638721005900be24586df067e1114181838d07e1009e001807f02b2003c0ad80c50272007c01382bf0006004c01286df005e1b2c3618306805f009403f80030dbe056c463802d84521cec145873c804f01fc0ac800f02b6031409c8017002251246f9805105ee163c21381ee804b004c00f807f02b605640628003001e005c008802d047e10fc58880770a92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33390 : (runProg 6 (evenMask 217) (s33390,get4 s33390 0) p33390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h24 h40 h56 h60 h80 h88 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u56 (R u40 (R u24 Z2850 24) 40) 56)
  have u54 := (R u56 (R u40 (R u24 Z2856 24) 40) 56)
  have u52 := (R u56 (R u40 (R u24 Z2859 24) 40) 56)
  have u64 := (R u56 (R u40 (R u24 Z2860 24) 40) 56)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R Z7691 u52 52),(R u1 Z3 1)⟩,⟨(R Z590 u16 16),Z4752,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1424,Z5385,Z1424,Z1424⟩,⟨Z2246,Z6442,Z2246,Z2246⟩⟩,⟨⟨Z158,Z3735,Z158,Z158⟩,⟨Z906,(R (R Z4901 u60 60) u124 124),Z906,Z906⟩,⟨(R u29 Z1567 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),(R Z6865 u55 55),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z293,Z4116,Z293,Z293⟩,⟨(R u93 Z1082 93),Z5062,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2604 113),(R Z7280 u52 52),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z488,Z4470,Z488,Z488⟩,⟨Z1304,(R (R Z5232 u60 60) u124 124),Z1304,Z1304⟩,⟨(R u109 Z2115 109),Z6074,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3023 u60 60),(R (R (R Z7456 u16 16) u54 54) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,(R (R Z7754 u52 52) u54 54),(R u65 Z30 65)⟩,⟨(R Z617 u80 80),Z4790,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1456,Z5426,Z1456,Z1456⟩,⟨Z2277,(R Z6586 u55 55),Z2277,Z2277⟩⟩,⟨⟨Z179,Z3854,Z179,Z179⟩,⟨Z941,Z4946,Z941,Z941⟩,⟨(R Z1654 u88 88),(R Z5590 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2482 u104 104),Z7039,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z325,(R Z4222 u103 103),Z325,Z325⟩,⟨(R Z1144 u88 88),Z5095,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1866 u104 104),(R (R Z5771 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2708 113),Z7317,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z507,(R Z4558 u103 103),Z507,Z507⟩,⟨Z1345,Z5275,Z1345,Z1345⟩,⟨Z2165,(R (R Z6174 u16 16) u80 80),Z2165,Z2165⟩,⟨(R Z3207 u125 125),(R (R (R (R Z7479 u16 16) u54 54) u55 55) u80 80),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R (R Z7822 u52 52) u64 64),(R u65 Z63 65)⟩,⟨Z696,(R Z4818 u103 103),Z696,Z696⟩,⟨(R u93 Z1490 93),Z5464,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6761,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3988,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z988,Z4980,Z988,Z988⟩,⟨Z1736,(R Z5627 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2510 113),(R Z7091 u55 55),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4314,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1197 u88 88),Z5136,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1957,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1957,Z1957⟩,⟨(R Z2784 u120 120),(R (R Z7404 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z543,(R Z4627 u103 103),Z543,Z543⟩,⟨Z1365,Z5325,Z1365,Z1365⟩,⟨Z2189,(R Z6278 u55 55),Z2189,Z2189⟩,⟨Z3306,(R Z7516 u52 52),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z771 u80 80),(R (R Z4856 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),Z5501,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2336 45),(R Z6801 u54 54),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z270,Z4042,Z270,Z270⟩,⟨Z1024,Z5014,Z1024,Z1024⟩,⟨Z1788,(R (R Z5669 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2550 113),(R (R (R Z7197 u16 16) u54 54) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z429,Z4382,Z429,Z429⟩,⟨(R u24 Z1215 24),Z5173,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u40 Z2034 40),Z5978,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z2970 u60 60),(R (R (R Z7438 u16 16) u52 52) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z562,Z4687,Z562,Z562⟩,⟨Z1402,Z5353,Z1402,Z1402⟩,⟨Z2225,Z6358,Z2225,Z2225⟩,⟨Z3359,(R Z7554 u52 52),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R Z7713 u54 54),(R u1 Z18 1)⟩,⟨Z595,Z4758,Z595,Z595⟩,⟨Z1434,(R Z5392 u103 103),Z1434,Z1434⟩,⟨Z2253,Z6506,Z2253,Z2253⟩⟩,⟨⟨Z163,Z3756,Z163,Z163⟩,⟨Z921,Z4911,Z921,Z921⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5556 u60 60) u124 124),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2395 45),(R (R Z6873 u52 52) u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z297,Z4147,Z297,Z297⟩,⟨Z1095,Z5074,Z1095,Z1095⟩,⟨(R u40 Z1836 40),Z5736,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2614 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z495,Z4506,Z495,Z495⟩,⟨Z1322,(R (R Z5244 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u109 Z2128 109),Z6094,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3041,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z35,Z3531,(R (R Z7765 u55 55) u64 64),Z35⟩,⟨(R u45 (R u29 Z638 29) 45),Z4797,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1463 u124 124),(R (R Z5440 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2286,(R Z6638 u55 55),Z2286,Z2286⟩⟩,⟨⟨Z183,Z3866,Z183,Z183⟩,⟨Z962,Z4954,Z962,Z962⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5600 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7072 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z332,Z4246,Z332,Z332⟩,⟨Z1148,(R Z5107 u103 103),Z1148,Z1148⟩,⟨(R Z1870 u104 104),(R (R Z5786 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2720 113),Z7346,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z511,(R Z4590 u103 103),Z511,Z511⟩,⟨Z1349,(R (R Z5295 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2176,Z6194,Z2176,Z2176⟩,⟨(R u127 Z3244 127),(R (R (R Z7483 u16 16) u55 55) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R (R (R Z7833 u52 52) u54 54) u55 55),(R u65 Z67 65)⟩,⟨(R Z719 u80 80),Z4828,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3996,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z992,(R (R Z4988 u60 60) u124 124),Z992,Z992⟩,⟨Z1753,Z5638,Z1753,Z1753⟩,⟨(R u113 Z2514 113),(R Z7152 u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u40 Z366 40),Z4330,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u24 Z1203 24),(R (R Z5145 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1969,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1969,Z1969⟩,⟨(R u127 Z2831 127),(R (R Z7409 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z547,(R (R (R Z4640 u60 60) u103 103) u124 124),Z547,Z547⟩,⟨Z1381,(R Z5332 u103 103),Z1381,Z1381⟩,⟨Z2198,(R (R Z6310 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3320,Z7522,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z776,Z4861,Z776,Z776⟩,⟨(R u93 Z1532 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2356 109),(R Z6813 u54 54),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z277,Z4070,Z277,Z277⟩,⟨Z1031,(R (R Z5026 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1801,Z5691,Z1801,Z1801⟩,⟨(R u113 Z2554 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4410 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5181,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u56 (R u40 Z2040 40) 56),(R Z6014 u55 55),(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,⟨Z2982,(R (R Z7442 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z567,(R (R Z4722 u60 60) u124 124),Z567,Z567⟩,⟨Z1408,(R (R Z5360 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2233,(R Z6378 u52 52),Z2233,Z2233⟩,⟨Z3375,(R (R Z7560 u54 54) u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R (R Z7723 u54 54) u55 55),(R u65 Z22 65)⟩,⟨Z605,Z4775,Z605,Z605⟩,⟨Z1441,(R (R Z5405 u60 60) u124 124),Z1441,Z1441⟩,⟨Z2264,Z6542,Z2264,Z2264⟩⟩,⟨⟨Z167,Z3762,Z167,Z167⟩,⟨Z926,Z4932,Z926,Z926⟩,⟨(R u93 Z1593 93),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z308,Z4162,Z308,Z308⟩,⟨Z1128,Z5081,Z1128,Z1128⟩,⟨Z1852,Z5745,Z1852,Z1852⟩,⟨Z2664,(R (R (R Z7301 u16 16) u52 52) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z499,Z4527,Z499,Z499⟩,⟨Z1329,(R (R Z5255 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2150,(R (R Z6110 u16 16) u80 80),Z2150,Z2150⟩,⟨(R Z3049 u124 124),(R (R Z7471 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R (R Z7782 u52 52) u54 54),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4804,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),Z5449,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2293 u124 124),(R Z6690 u55 55),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z187,Z3875,Z187,Z187⟩,⟨Z970,Z4960,Z970,Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5608,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2494 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4258,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1160,Z5116,Z1160,Z1160⟩,⟨(R u109 Z1906 109),(R (R Z5799 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R Z7382 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z522,Z4596,Z522,Z522⟩,⟨Z1354,Z5305,Z1354,Z1354⟩,⟨Z2180,(R (R Z6234 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z724,Z4840,Z724,Z724⟩,⟨(R u29 Z1504 29),(R Z5481 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6786 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z244,Z4013,Z244,Z244⟩,⟨(R u24 Z1000 24),(R (R Z4999 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1760,(R (R Z5650 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z7174,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4342,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1207 24),Z5150,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z1974 u104 104),(R (R Z5854 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2927 113),(R (R (R Z7417 u16 16) u52 52) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z554,(R (R Z4663 u60 60) u124 124),Z554,Z554⟩,⟨Z1388,Z5338,Z1388,Z1388⟩,⟨Z2212,(R (R (R Z6330 u16 16) u54 54) u80 80),Z2212,Z2212⟩,⟨Z3333,(R Z7533 u52 52),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4869,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1536 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2360 109),(R Z6834 u54 54),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z285,(R Z4089 u103 103),Z285,Z285⟩,⟨(R Z1038 u88 88),Z5036,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1815,(R Z5709 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2558 113),(R Z7226 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z459,Z4426,Z459,Z459⟩,⟨Z1254,Z5202,Z1254,Z1254⟩,⟨(R u56 (R u40 Z2046 40) 56),Z6034,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨Z2992,(R (R (R Z7447 u16 16) u52 52) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z574,Z4735,Z574,Z574⟩,⟨Z1412,(R (R Z5370 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2237,(R Z6398 u64 64),Z2237,Z2237⟩,⟨Z3408,(R Z7599 u52 52),Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R Z7740 u64 64),(R u65 Z26 65)⟩,⟨(R Z612 u80 80),Z4785,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1447,Z5420,Z1447,Z1447⟩,⟨Z2270,Z6562,Z2270,Z2270⟩⟩,⟨⟨Z175,Z3830,Z175,Z175⟩,⟨Z932,Z4940,Z932,Z932⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5578 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,(R (R (R Z6940 u16 16) u52 52) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z317,Z4190,Z317,Z317⟩,⟨Z1140,Z5091,Z1140,Z1140⟩,⟨Z1859,(R (R Z5758 u60 60) u124 124),Z1859,Z1859⟩,⟨(R Z2677 u120 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z503,Z4547,Z503,Z503⟩,⟨Z1336,Z5266,Z1336,Z1336⟩,⟨Z2158,Z6130,Z2158,Z2158⟩,⟨(R (R Z3182 u54 54) u64 64),(R (R (R (R Z7475 u16 16) u52 52) u55 55) u80 80),(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R (R Z7793 u55 55) u64 64),(R u1 Z43 1)⟩,⟨(R Z692 u16 16),Z4811,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1485 93),Z5457,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z191,Z3879,Z191,Z191⟩,⟨Z983,Z4973,Z983,Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5612,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),Z7085,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4294,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1191,Z5127,Z1191,Z1191⟩,⟨Z1931,(R (R Z5814 u60 60) u124 124),Z1931,Z1931⟩,⟨Z2780,(R (R Z7398 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z536,(R (R Z4612 u60 60) u124 124),Z536,Z536⟩,⟨Z1358,Z5317,Z1358,Z1358⟩,⟨Z2185,Z6254,Z2185,Z2185⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7496 u54 54),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z748 u16 16),Z4850,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1508 29),Z5492,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z262,Z4032,Z262,Z262⟩,⟨Z1017,Z5007,Z1017,Z1017⟩,⟨Z1765,(R (R Z5660 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2530 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4362,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z5165 u103 103),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u40 Z1984 40),Z5954,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R Z2942 u125 125),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z558,Z4668,Z558,Z558⟩,⟨Z1394,Z5345,Z1394,Z1394⟩,⟨Z2219,(R (R Z6342 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3352,Z7549,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3725,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4886 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),(R Z6850 u52 52),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z289,(R (R Z4111 u60 60) u124 124),Z289,Z289⟩,⟨(R u29 Z1044 29),(R (R Z5044 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,Z5720,Z1820,Z1820⟩,⟨(R u49 Z2590 49),Z7254,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z475,Z4452,Z475,Z475⟩,⟨(R u93 Z1287 93),Z5211,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 (R u40 Z2050 40) 56),Z6050,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R Z2996 u124 124),(R (R Z7451 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z581,Z4741,Z581,Z581⟩,⟨Z1416,Z5377,Z1416,Z1416⟩,⟨Z2241,Z6422,Z2241,Z2241⟩,⟨Z3427,(R Z7620 u52 52),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3454,(R Z7699 u52 52),(R u1 Z4 1)⟩,⟨(R Z591 u16 16),Z4753,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1425,(R (R Z5387 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2247,(R Z6446 u64 64),Z2247,Z2247⟩⟩,⟨⟨Z160,Z3737,Z160,Z160⟩,⟨Z907,Z4906,Z907,Z907⟩,⟨(R u93 Z1580 93),Z5549,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2384 45),(R Z6868 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z294,Z4122,Z294,Z294⟩,⟨(R u93 Z1083 93),Z5063,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1829 40),(R Z5730 u103 103),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2605 113),(R (R Z7282 u52 52) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z489,(R Z4481 u103 103),Z489,Z489⟩,⟨Z1307,Z5237,Z1307,Z1307⟩,⟨(R u109 Z2116 109),(R Z6078 u52 52),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3024 u60 60) u63 63),(R (R (R Z7457 u16 16) u55 55) u80 80),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,(R Z7756 u52 52),(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4791 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1460,(R (R Z5428 u60 60) u124 124),Z1460,Z1460⟩,⟨Z2279,Z6594,Z2279,Z2279⟩⟩,⟨⟨Z180,Z3855,Z180,Z180⟩,⟨Z957,Z4947,Z957,Z957⟩,⟨(R Z1655 u80 80),Z5593,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7052 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z328,Z4234,Z328,Z328⟩,⟨(R Z1145 u88 88),(R (R Z5099 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1867 u104 104),Z5772,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2713 113),Z7318,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z508,(R Z4560 u103 103),Z508,Z508⟩,⟨Z1346,(R (R Z5282 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2170,Z6178,Z2170,Z2170⟩,⟨(R Z3208 u125 125),(R (R (R Z7480 u16 16) u54 54) u80 80),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R (R Z7823 u54 54) u55 55),(R u65 Z64 65)⟩,⟨Z714,Z4820,Z714,Z714⟩,⟨(R u93 Z1491 93),(R Z5465 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z218,Z3989,Z218,Z218⟩,⟨Z989,Z4981,Z989,Z989⟩,⟨Z1749,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z7092,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u40 Z360 40),Z4318,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1198 u88 88),(R Z5140 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1960,(R Z5826 u103 103),Z1960,Z1960⟩,⟨Z2785,(R (R (R Z7405 u16 16) u52 52) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z544,(R Z4628 u103 103),Z544,Z544⟩,⟨Z1368,Z5329,Z1368,Z1368⟩,⟨Z2191,(R (R Z6294 u16 16) u80 80),Z2191,Z2191⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7517 u54 54),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z772 u80 80),Z4857,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2337 45),Z6803,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z273,Z4050,Z273,Z273⟩,⟨Z1025,(R (R Z5018 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1789,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2551 113),(R (R (R Z7198 u16 16) u55 55) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4386,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z5175 u60 60) u124 124),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z5990,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R Z2972 u60 60),(R (R (R Z7439 u16 16) u54 54) u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z563,(R (R Z4699 u60 60) u124 124),Z563,Z563⟩,⟨Z1403,(R Z5355 u103 103),Z1403,Z1403⟩,⟨Z2229,Z6362,Z2229,Z2229⟩,⟨Z3366,(R (R Z7556 u52 52) u64 64),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R (R Z7718 u52 52) u54 54),(R u65 Z19 65)⟩,⟨Z599,(R (R Z4765 u60 60) u124 124),Z599,Z599⟩,⟨(R Z1437 u60 60),(R (R (R Z5394 u60 60) u103 103) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2255,(R Z6510 u52 52),Z2255,Z2255⟩⟩,⟨⟨Z164,Z3758,Z164,Z164⟩,⟨Z922,(R Z4913 u103 103),Z922,Z922⟩,⟨(R u93 Z1590 93),(R Z5559 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2397 45),(R Z6875 u54 54),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z298,Z4156,Z298,Z298⟩,⟨(R u24 Z1107 24),Z5075,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1846,Z5738,Z1846,Z1846⟩,⟨(R u113 Z2615 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z496,Z4520,Z496,Z496⟩,⟨Z1323,Z5247,Z1323,Z1323⟩,⟨Z2133,(R Z6098 u64 64),Z2133,Z2133⟩,⟨(R u127 Z3042 127),(R (R (R Z7468 u16 16) u52 52) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,(R Z7776 u52 52),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4799,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1464 u124 124),Z5443,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2289 u124 124),(R (R Z6658 u52 52) u55 55),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z184,Z3868,Z184,Z184⟩,⟨Z967,Z4955,Z967,Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5601,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z7076 u16 16) u52 52) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z334,Z4247,Z334,Z334⟩,⟨(R u24 Z1149 24),Z5108,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1871,(R Z5791 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2726 113),(R Z7347 u52 52),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,(R Z4591 u103 103),Z512,Z512⟩,⟨Z1350,Z5298,Z1350,Z1350⟩,⟨Z2177,Z6198,Z2177,Z2177⟩,⟨(R u127 Z3245 127),(R (R (R Z7484 u16 16) u55 55) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R (R (R Z7839 u52 52) u55 55) u64 64),(R u65 Z68 65)⟩,⟨(R Z720 u80 80),(R Z4830 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5474,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2322 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z232 65),Z4001,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z994 24),Z4991,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1755,(R (R Z5640 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z7157 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u40 (R u24 Z369 24) 40),Z4334,(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨(R u24 Z1204 24),Z5146,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z1971 u104 104),(R (R Z5840 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z548,Z4651,Z548,Z548⟩,⟨Z1383,Z5334,Z1383,Z1383⟩,⟨Z2199,(R (R Z6314 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3323,Z7524,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4862,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),Z5522,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z6815,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z281,Z4074,Z281,Z281⟩,⟨Z1035,(R Z5031 u103 103),Z1035,Z1035⟩,⟨(R Z1812 u103 103),Z5693,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),Z7206,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4411 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z5184 u60 60) u124 124),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6018,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z2989,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z568,(R (R Z4723 u60 60) u124 124),Z568,Z568⟩,⟨Z1409,(R Z5365 u103 103),Z1409,Z1409⟩,⟨Z2234,(R Z6386 u55 55),Z2234,Z2234⟩,⟨Z3382,(R Z7582 u52 52),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R (R Z7726 u54 54) u64 64),(R u65 Z23 65)⟩,⟨Z606,(R Z4776 u103 103),Z606,Z606⟩,⟨Z1442,(R (R Z5409 u60 60) u124 124),Z1442,Z1442⟩,⟨(R Z2266 u60 60),(R Z6546 u52 52),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z172,Z3763,Z172,Z172⟩,⟨Z927,(R (R Z4934 u60 60) u124 124),Z927,Z927⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5564 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6925,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z309,(R (R Z4178 u60 60) u124 124),Z309,Z309⟩,⟨Z1131,Z5083,Z1131,Z1131⟩,⟨Z1853,(R (R Z5750 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2670,(R (R (R Z7302 u16 16) u54 54) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z500,Z4529,Z500,Z500⟩,⟨Z1330,Z5262,Z1330,Z1330⟩,⟨Z2151,Z6114,Z2151,Z2151⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7472 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3581,(R Z7784 u52 52),(R u1 Z40 1)⟩,⟨Z671,(R Z4805 u103 103),Z671,Z671⟩,⟨(R u29 Z1476 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2294 u124 124),(R (R Z6698 u55 55) u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z188,Z3876,Z188,Z188⟩,⟨Z979,Z4961,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5609 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2496 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4278,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1186,Z5117,Z1186,Z1186⟩,⟨(R u109 Z1917 109),(R (R Z5804 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2777,(R (R Z7387 u52 52) u64 64),Z2777,Z2777⟩⟩,⟨⟨Z524,Z4602,Z524,Z524⟩,⟨Z1355,(R (R Z5310 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2182,Z6238,Z2182,Z2182⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z87,Z3637,Z87,Z87⟩,⟨(R Z745 u16 16),(R Z4841 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,(R (R (R Z6787 u16 16) u52 52) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z247,Z4016,Z247,Z247⟩,⟨(R u24 Z1001 24),(R Z5004 u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1761,Z5654,Z1761,Z1761⟩,⟨(R u113 Z2519 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4348,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z5154 u60 60) u124 124),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1975,Z5855,Z1975,Z1975⟩,⟨(R u113 Z2933 113),(R (R (R Z7418 u16 16) u54 54) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z555,(R (R Z4664 u60 60) u124 124),Z555,Z555⟩,⟨Z1389,Z5340,Z1389,Z1389⟩,⟨Z2213,(R (R (R Z6334 u16 16) u55 55) u80 80),Z2213,Z2213⟩,⟨Z3337,(R Z7535 u55 55),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4873 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1552,Z5535,Z1552,Z1552⟩,⟨(R u109 Z2361 109),(R Z6835 u55 55),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z286,(R Z4091 u103 103),Z286,Z286⟩,⟨(R Z1040 u88 88),Z5037,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1817 u103 103),Z5712,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2574,(R Z7243 u54 54),Z2574,Z2574⟩⟩,⟨⟨Z466,Z4436,Z466,Z466⟩,⟨(R u29 Z1255 29),Z5203,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6038,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R Z2993 u124 124),(R (R (R Z7448 u16 16) u54 54) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z575,Z4737,Z575,Z575⟩,⟨Z1413,Z5373,Z1413,Z1413⟩,⟨Z2238,Z6406,Z2238,Z2238⟩,⟨Z3412,(R Z7612 u52 52),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3496,(R Z7748 u52 52),(R u65 Z27 65)⟩,⟨(R Z613 u80 80),Z4787,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1450,Z5421,Z1450,Z1450⟩,⟨Z2272,(R Z6566 u64 64),Z2272,Z2272⟩⟩,⟨⟨Z176,Z3843,Z176,Z176⟩,⟨Z933,Z4941,Z933,Z933⟩,⟨Z1639,Z5579,Z1639,Z1639⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6941 u16 16) u54 54) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z320,Z4194,Z320,Z320⟩,⟨Z1141,Z5092,Z1141,Z1141⟩,⟨Z1860,(R Z5762 u103 103),Z1860,Z1860⟩,⟨(R Z2678 u124 124),Z7309,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z504,Z4553,Z504,Z504⟩,⟨Z1337,(R Z5269 u103 103),Z1337,Z1337⟩,⟨Z2159,Z6142,Z2159,Z2159⟩,⟨Z3195,(R (R (R Z7476 u16 16) u52 52) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R (R Z7818 u52 52) u54 54),(R u1 Z44 1)⟩,⟨(R Z693 u16 16),Z4815,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1486 93),Z5459,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z192,Z3881,Z192,Z192⟩,⟨Z984,Z4974,Z984,Z984⟩,⟨Z1712,(R (R Z5614 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2507 113),Z7086,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z353,Z4296,Z353,Z353⟩,⟨Z1193,(R Z5130 u103 103),Z1193,Z1193⟩,⟨(R u40 Z1937 40),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2781 u120 120),(R (R Z7400 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z539,(R Z4623 u103 103),Z539,Z539⟩,⟨Z1359,Z5318,Z1359,Z1359⟩,⟨Z2186,Z6258,Z2186,Z2186⟩,⟨(R u127 Z3293 127),Z7498,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z750,(R Z4851 u103 103),Z750,Z750⟩,⟨(R u29 Z1509 29),Z5494,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z264,(R (R Z4038 u60 60) u124 124),Z264,Z264⟩,⟨Z1018,(R (R Z5009 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1770,Z5661,Z1770,Z1770⟩,⟨(R u49 Z2531 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4370,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1212 24),(R Z5166 u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u40 Z2031 40),Z5962,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2946,(R (R Z7434 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z559,(R (R Z4682 u60 60) u124 124),Z559,Z559⟩,⟨Z1395,Z5347,Z1395,Z1395⟩,⟨Z2222,(R (R Z6343 u16 16) u80 80),Z2222,Z2222⟩,⟨Z3353,(R Z7551 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3726,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z883,Z4887,Z883,Z883⟩,⟨(R u29 Z1556 29),Z5542,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2365 109),(R Z6852 u55 55),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z290,(R (R Z4112 u60 60) u124 124),Z290,Z290⟩,⟨(R u93 Z1070 93),(R (R Z5048 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,(R (R Z5722 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z7262,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z478,(R (R Z4458 u60 60) u124 124),Z478,Z478⟩,⟨(R u93 Z1292 93),Z5217,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2052 40),Z6058,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R Z2998 u124 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z585,(R Z4743 u103 103),Z585,Z585⟩,⟨Z1418,(R (R Z5379 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2242,(R Z6426 u52 52),Z2242,Z2242⟩,⟨Z3433,(R (R Z7622 u52 52) u64 64),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3456,(R Z7704 u64 64),(R u1 Z8 1)⟩,⟨Z593,Z4756,Z593,Z593⟩,⟨Z1427,(R Z5390 u103 103),Z1427,Z1427⟩,⟨Z2249,Z6494,Z2249,Z2249⟩⟩,⟨⟨Z161,Z3738,Z161,Z161⟩,⟨Z908,Z4909,Z908,Z908⟩,⟨(R u93 Z1581 93),(R Z5551 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),(R (R Z6869 u52 52) u54 54),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z295,Z4134,Z295,Z295⟩,⟨(R u93 Z1088 93),Z5068,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u40 Z1831 40),Z5733,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2612 113),(R Z7284 u54 54),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z491,Z4494,Z491,Z491⟩,⟨Z1315,(R Z5239 u103 103),Z1315,Z1315⟩,⟨(R u109 Z2121 109),(R Z6086 u55 55),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3037 127),(R (R Z7458 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R (R Z7758 u52 52) u64 64),(R u65 Z32 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4793,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1461 u124 124),Z5434,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2281,(R Z6598 u64 64),Z2281,Z2281⟩⟩,⟨⟨Z181,Z3857,Z181,Z181⟩,⟨Z959,(R (R Z4949 u60 60) u124 124),Z959,Z959⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5595 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),Z7054,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z329,(R (R Z4242 u60 60) u124 124),Z329,Z329⟩,⟨Z1146,Z5100,Z1146,Z1146⟩,⟨Z1868,(R (R Z5776 u60 60) u124 124),Z1868,Z1868⟩,⟨(R u113 Z2714 113),(R Z7319 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z509,(R (R Z4579 u60 60) u124 124),Z509,Z509⟩,⟨Z1347,(R Z5286 u103 103),Z1347,Z1347⟩,⟨Z2171,Z6182,Z2171,Z2171⟩,⟨(R Z3209 u125 125),(R (R (R Z7481 u16 16) u54 54) u80 80),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R Z7824 u54 54),(R u65 Z65 65)⟩,⟨Z715,(R (R Z4823 u60 60) u124 124),Z715,Z715⟩,⟨(R u93 Z1493 93),Z5466,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z6768,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3990,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z990 24),(R Z4983 u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1750,Z5633,Z1750,Z1750⟩,⟨(R u113 Z2512 113),(R Z7139 u52 52),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u40 (R u24 Z363 24) 40),Z4322,(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨(R Z1199 u88 88),Z5141,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1967,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1967,Z1967⟩,⟨(R Z2786 u120 120),(R (R (R Z7406 u16 16) u54 54) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z545,(R Z4632 u103 103),Z545,Z545⟩,⟨Z1369,Z5330,Z1369,Z1369⟩,⟨Z2194,(R (R Z6298 u16 16) u80 80),Z2194,Z2194⟩,⟨Z3317,(R Z7518 u55 55),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z773 u80 80),Z4859,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1530 93),Z5511,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2338 45),(R Z6805 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z275,Z4062,Z275,Z275⟩,⟨Z1029,Z5019,Z1029,Z1029⟩,⟨Z1799,(R Z5685 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2552 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4390 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5176,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z6002,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z2978,(R (R (R Z7440 u16 16) u55 55) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z564,(R (R Z4700 u60 60) u124 124),Z564,Z564⟩,⟨Z1406,Z5357,Z1406,Z1406⟩,⟨Z2230,Z6366,Z2230,Z2230⟩,⟨Z3372,(R (R Z7557 u54 54) u55 55),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R (R Z7719 u52 52) u55 55),(R u65 Z20 65)⟩,⟨Z600,Z4768,Z600,Z600⟩,⟨(R Z1439 u60 60),(R (R Z5400 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2257,(R Z6518 u55 55),Z2257,Z2257⟩⟩,⟨⟨Z165,Z3759,Z165,Z165⟩,⟨Z923,Z4916,Z923,Z923⟩,⟨(R u93 Z1591 93),(R Z5560 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),(R (R Z6877 u54 54) u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z299,(R Z4158 u103 103),Z299,Z299⟩,⟨(R Z1120 u54 54),Z5079,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1847,(R (R Z5740 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z497,(R Z4521 u103 103),Z497,Z497⟩,⟨Z1327,Z5251,Z1327,Z1327⟩,⟨Z2136,Z6102,Z2136,Z2136⟩,⟨(R u127 Z3043 127),(R (R (R Z7469 u16 16) u54 54) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R Z7778 u55 55),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4802,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1465 u124 124),(R Z5446 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2291 u124 124),(R Z6662 u52 52),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z185,Z3873,Z185,Z185⟩,⟨Z968,Z4957,Z968,Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5603,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),(R (R (R Z7077 u16 16) u54 54) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z340,Z4254,Z340,Z340⟩,⟨(R u24 Z1153 24),Z5110,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u45 Z1873 45),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2731 u125 125),(R Z7378 u54 54),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z518,(R Z4592 u103 103),Z518,Z518⟩,⟨Z1351,(R (R Z5300 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2178,(R Z6210 u52 52),Z2178,Z2178⟩,⟨(R u127 Z3246 127),(R (R (R (R Z7485 u16 16) u55 55) u64 64) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R (R Z7841 u52 52) u64 64),(R u65 Z69 65)⟩,⟨(R Z721 u80 80),(R (R Z4835 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1501 29),Z5475,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z233 65),Z4002,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z995 24),Z4996,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1756,(R (R Z5644 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R (R Z7162 u52 52) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u40 (R u24 Z372 24) 40),Z4336,(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5148,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R Z1972 u104 104),(R (R Z5844 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2895 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z550,Z4656,Z550,Z550⟩,⟨Z1384,Z5335,Z1384,Z1384⟩,⟨Z2209,(R (R Z6322 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3327,(R Z7525 u52 52),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4865 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z5526,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2358 109),(R Z6817 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z282,Z4078,Z282,Z282⟩,⟨(R Z1036 u88 88),(R (R (R Z5033 u60 60) u103 103) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1813 u103 103),(R (R Z5699 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2556 113),Z7212,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4414,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z5190 u60 60) u124 124),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z6026 u64 64),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z2990,(R (R Z7444 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z569,(R (R Z4724 u60 60) u124 124),Z569,Z569⟩,⟨Z1410,Z5367,Z1410,Z1410⟩,⟨Z2235,Z6390,Z2235,Z2235⟩,⟨Z3384,(R Z7584 u55 55),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R Z7731 u64 64),(R u65 Z24 65)⟩,⟨Z607,(R (R Z4781 u60 60) u124 124),Z607,Z607⟩,⟨Z1444,Z5410,Z1444,Z1444⟩,⟨(R Z2268 u60 60),(R Z6554 u55 55),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z173,Z3764,Z173,Z173⟩,⟨Z930,Z4937,Z930,Z930⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5569 u60 60) u124 124),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2421 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z314,(R (R Z4179 u60 60) u124 124),Z314,Z314⟩,⟨Z1138,(R (R Z5085 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1854,(R Z5753 u103 103),Z1854,Z1854⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7303 u16 16) u55 55) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z501,(R (R Z4542 u60 60) u124 124),Z501,Z501⟩,⟨Z1332,Z5263,Z1332,Z1332⟩,⟨Z2152,Z6118,Z2152,Z2152⟩,⟨Z3158,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3582,(R (R Z7786 u52 52) u64 64),(R u1 Z41 1)⟩,⟨Z688,Z4808,Z688,Z688⟩,⟨(R u29 Z1483 29),Z5452,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z189,Z3877,Z189,Z189⟩,⟨Z980,(R (R Z4963 u60 60) u124 124),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5610,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2497 49),Z7082,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4280,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1187,Z5122,Z1187,Z1187⟩,⟨(R Z1920 u103 103),(R (R Z5808 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2778,(R (R Z7388 u54 54) u55 55),Z2778,Z2778⟩⟩,⟨⟨Z525,Z4604,Z525,Z525⟩,⟨Z1356,Z5313,Z1356,Z1356⟩,⟨Z2183,Z6242,Z2183,Z2183⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7492,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨(R Z746 u16 16),(R (R Z4846 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5486 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2330 45),(R (R (R Z6788 u16 16) u54 54) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z255,(R Z4019 u103 103),Z255,Z255⟩,⟨Z1003,Z5005,Z1003,Z1003⟩,⟨Z1762,Z5657,Z1762,Z1762⟩,⟨(R u113 Z2521 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4358 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1209 24),Z5155,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z1976 u104 104),(R (R Z5860 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2934 113),(R (R (R Z7419 u16 16) u55 55) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z556,Z4666,Z556,Z556⟩,⟨Z1391,Z5341,Z1391,Z1391⟩,⟨Z2217,(R (R Z6338 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3339,(R Z7538 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4880 u60 60) u103 103) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,Z5536,Z1553,Z1553⟩,⟨(R u109 Z2362 109),(R Z6842 u52 52),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z287,Z4094,Z287,Z287⟩,⟨(R Z1041 u88 88),(R (R Z5039 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1818,(R (R Z5714 u60 60) u124 124),Z1818,Z1818⟩,⟨Z2575,Z7245,Z2575,Z2575⟩⟩,⟨⟨Z471,Z4442,Z471,Z471⟩,⟨(R u93 Z1281 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2048 40),(R (R Z6042 u16 16) u80 80),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z2994 u124 124),(R (R (R Z7449 u16 16) u55 55) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z579,Z4738,Z579,Z579⟩,⟨Z1414,(R Z5374 u103 103),Z1414,Z1414⟩,⟨Z2239,Z6410,Z2239,Z2239⟩,⟨Z3413,(R Z7617 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R Z7750 u55 55),(R u65 Z28 65)⟩,⟨(R Z614 u80 80),Z4788,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1451,(R Z5423 u103 103),Z1451,Z1451⟩,⟨Z2273,Z6574,Z2273,Z2273⟩⟩,⟨⟨Z177,Z3847,Z177,Z177⟩,⟨Z934,Z4942,Z934,Z934⟩,⟨Z1645,(R (R Z5584 u60 60) u124 124),Z1645,Z1645⟩,⟨Z2467,(R (R Z6944 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z321,Z4206,Z321,Z321⟩,⟨(R Z1142 u88 88),Z5093,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1864,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1864,Z1864⟩,⟨(R (R Z2679 u120 120) u124 124),Z7311,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z505,Z4556,Z505,Z505⟩,⟨Z1341,Z5270,Z1341,Z1341⟩,⟨Z2161,(R Z6146 u52 52),Z2161,Z2161⟩,⟨Z3199,(R (R (R Z7477 u16 16) u52 52) u80 80),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R (R Z7819 u52 52) u55 55),(R u1 Z45 1)⟩,⟨(R Z694 u16 16),Z4816,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z6754,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z193,Z3974,Z193,Z193⟩,⟨Z985,(R (R Z4976 u60 60) u124 124),Z985,Z985⟩,⟨Z1734,Z5620,Z1734,Z1734⟩,⟨(R u113 Z2508 113),Z7088,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4302 u60 60) u124 124),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1195 u88 88),Z5133,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1949 u54 54),(R Z5821 u103 103),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R Z2782 u120 120),(R (R Z7401 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z541,(R Z4624 u103 103),Z541,Z541⟩,⟨Z1360,Z5322,Z1360,Z1360⟩,⟨Z2187,Z6266,Z2187,Z2187⟩,⟨(R u127 Z3294 127),(R Z7500 u64 64),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z767,Z4852,Z767,Z767⟩,⟨(R u29 Z1510 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z267,(R (R Z4039 u60 60) u124 124),Z267,Z267⟩,⟨Z1019,Z5010,Z1019,Z1019⟩,⟨Z1773,(R Z5664 u103 103),Z1773,Z1773⟩,⟨(R u49 Z2532 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z406,Z4374,Z406,Z406⟩,⟨(R u24 Z1213 24),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u40 Z2032 40),(R (R Z5970 u16 16) u80 80),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2965,(R (R Z7435 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z560,(R (R Z4683 u60 60) u124 124),Z560,Z560⟩,⟨Z1396,(R (R Z5349 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2223,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2223,Z2223⟩,⟨Z3355,(R (R Z7552 u52 52) u54 54),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z894,(R (R Z4891 u60 60) u124 124),Z894,Z894⟩,⟨(R u29 Z1564 29),Z5544,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2381,(R Z6855 u64 64),Z2381,Z2381⟩⟩,⟨⟨Z291,Z4114,Z291,Z291⟩,⟨(R u93 Z1076 93),Z5049,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1823 40),(R Z5726 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2602 113),(R Z7264 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z483,(R (R Z4459 u60 60) u124 124),Z483,Z483⟩,⟨(R u93 Z1293 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6062,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,(R (R Z7454 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z587 u16 16),Z4745,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1419,Z5383,Z1419,Z1419⟩,⟨Z2243,(R Z6434 u55 55),Z2243,Z2243⟩,⟨Z3434,(R (R Z7623 u54 54) u55 55),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3458,(R Z7712 u52 52),(R u1 Z12 1)⟩,⟨Z594,Z4757,Z594,Z594⟩,⟨Z1430,(R Z5391 u103 103),Z1430,Z1430⟩,⟨Z2251,Z6498,Z2251,Z2251⟩⟩,⟨⟨Z162,Z3739,Z162,Z162⟩,⟨Z920,Z4910,Z920,Z920⟩,⟨(R u93 Z1582 93),Z5554,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2393 45),(R Z6871 u52 52),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z296,Z4138,Z296,Z296⟩,⟨Z1091,(R (R Z5070 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1833,(R (R Z5735 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R (R Z7286 u54 54) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z492,(R (R Z4502 u60 60) u124 124),Z492,Z492⟩,⟨Z1321,Z5242,Z1321,Z1321⟩,⟨(R u109 Z2122 109),Z6090,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3038 127),(R (R Z7459 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R Z7760 u54 54),(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4796 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1462 u124 124),Z5438,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2283,(R Z6630 u52 52),Z2283,Z2283⟩⟩,⟨⟨Z182,Z3861,Z182,Z182⟩,⟨Z960,Z4952,Z960,Z960⟩,⟨(R (R Z1657 u80 80) u88 88),Z5599,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7068 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z331,(R (R Z4243 u60 60) u124 124),Z331,Z331⟩,⟨(R Z1147 u88 88),Z5105,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1869 u104 104),(R (R Z5780 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2719 113),(R Z7326 u52 52),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z510,(R (R Z4580 u60 60) u124 124),Z510,Z510⟩,⟨Z1348,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1348,Z1348⟩,⟨Z2174,Z6190,Z2174,Z2174⟩,⟨(R u127 Z3242 127),(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R Z7831 u64 64),(R u65 Z66 65)⟩,⟨(R Z718 u80 80),Z4827,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1494 93),Z5467,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3994,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z991,Z4986,Z991,Z991⟩,⟨Z1751,(R (R Z5635 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2513 113),(R Z7144 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4326,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1202 24),Z5143,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1968,(R Z5830 u103 103),Z1968,Z1968⟩,⟨(R u127 Z2828 127),(R (R Z7408 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z546,(R (R (R Z4639 u60 60) u103 103) u124 124),Z546,Z546⟩,⟨Z1380,Z5331,Z1380,Z1380⟩,⟨Z2197,(R (R Z6306 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3319,(R Z7521 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z774 u80 80),(R Z4860 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1531 93),Z5516,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2339 45),(R Z6812 u52 52),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z276,Z4066,Z276,Z276⟩,⟨Z1030,(R Z5021 u103 103),Z1030,Z1030⟩,⟨Z1800,(R (R Z5690 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2553 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4402,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1218 24),(R (R Z5180 u60 60) u124 124),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u40 Z2039 40),(R Z6006 u52 52),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2979,(R (R Z7441 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z565,Z4702,Z565,Z565⟩,⟨Z1407,Z5358,Z1407,Z1407⟩,⟨Z2232,Z6374,Z2232,Z2232⟩,⟨Z3373,(R Z7558 u54 54),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R (R Z7722 u52 52) u64 64),(R u65 Z21 65)⟩,⟨Z601,Z4770,Z601,Z601⟩,⟨Z1440,Z5403,Z1440,Z1440⟩,⟨Z2260,Z6534,Z2260,Z2260⟩⟩,⟨⟨Z166,Z3760,Z166,Z166⟩,⟨Z924,(R (R Z4918 u60 60) u124 124),Z924,Z924⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5561 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6880 u55 55) u64 64),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z300,(R Z4160 u103 103),Z300,Z300⟩,⟨Z1127,(R Z5080 u103 103),Z1127,Z1127⟩,⟨Z1848,(R (R Z5744 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2617 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z498,(R Z4523 u103 103),Z498,Z498⟩,⟨Z1328,Z5253,Z1328,Z1328⟩,⟨Z2144,Z6106,Z2144,Z2144⟩,⟨(R u127 Z3044 127),(R (R (R Z7470 u16 16) u55 55) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R Z7781 u64 64),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4803,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z5448,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2292 u124 124),(R (R Z6670 u52 52) u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z186,Z3874,Z186,Z186⟩,⟨Z969,(R Z4958 u103 103),Z969,Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5605 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),(R (R (R Z7078 u16 16) u55 55) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z343,Z4256,Z343,Z343⟩,⟨(R u24 Z1154 24),(R (R Z5112 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1905 109),(R Z5794 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z7380,Z2768,Z2768⟩⟩,⟨⟨Z519,Z4595,Z519,Z519⟩,⟨Z1353,(R (R Z5304 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2179,(R Z6218 u55 55),Z2179,Z2179⟩,⟨(R u127 Z3254 127),(R (R Z7486 u16 16) u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R (R Z7843 u54 54) u55 55),(R u65 Z70 65)⟩,⟨Z722,Z4838,Z722,Z722⟩,⟨(R u29 Z1503 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z239 65),Z4006,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z997,Z4997,Z997,Z997⟩,⟨Z1759,Z5645,Z1759,Z1759⟩,⟨(R u113 Z2517 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z380,(R Z4337 u103 103),Z380,Z380⟩,⟨(R u24 Z1206 24),(R Z5149 u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z1973 u104 104),(R (R Z5850 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2921 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z551,(R (R Z4662 u60 60) u124 124),Z551,Z551⟩,⟨Z1385,(R (R Z5337 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2211,(R (R (R Z6326 u16 16) u52 52) u80 80),Z2211,Z2211⟩,⟨Z3328,Z7532,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4868 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1535 93),Z5527,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2359 109),(R Z6833 u52 52),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z284,Z4088,Z284,Z284⟩,⟨(R Z1037 u88 88),(R Z5034 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1814 u103 103),(R (R Z5705 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),(R Z7214 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z455,Z4422,Z455,Z455⟩,⟨(R u24 Z1222 24),Z5198,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u40 Z2045 40),Z6030,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2991,(R (R Z7446 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z573,Z4734,Z573,Z573⟩,⟨Z1411,Z5368,Z1411,Z1411⟩,⟨Z2236,Z6394,Z2236,Z2236⟩,⟨Z3385,(R Z7587 u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R Z7735 u52 52),(R u65 Z25 65)⟩,⟨Z611,Z4784,Z611,Z611⟩,⟨Z1445,(R (R Z5415 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2269,Z6558,Z2269,Z2269⟩⟩,⟨⟨Z174,Z3823,Z174,Z174⟩,⟨Z931,Z4939,Z931,Z931⟩,⟨Z1606,(R (R Z5574 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6935 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z315,(R (R Z4180 u60 60) u124 124),Z315,Z315⟩,⟨Z1139,Z5090,Z1139,Z1139⟩,⟨Z1858,Z5754,Z1858,Z1858⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7305 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z502,(R (R Z4543 u60 60) u124 124),Z502,Z502⟩,⟨Z1335,(R (R Z5265 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2156,Z6126,Z2156,Z2156⟩,⟨(R Z3181 u64 64),(R (R (R (R Z7474 u16 16) u52 52) u54 54) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3585,(R (R Z7790 u54 54) u64 64),(R u1 Z42 1)⟩,⟨Z689,(R (R Z4810 u60 60) u124 124),Z689,Z689⟩,⟨(R u93 Z1484 93),(R Z5456 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z6729,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z190,Z3878,Z190,Z190⟩,⟨Z981,Z4968,Z981,Z981⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5611,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2498 49),Z7084,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4284 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1190,(R (R Z5124 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1924,Z5809,Z1924,Z1924⟩,⟨Z2779,(R (R Z7391 u54 54) u64 64),Z2779,Z2779⟩⟩,⟨⟨Z531,(R (R Z4611 u60 60) u124 124),Z531,Z531⟩,⟨Z1357,Z5316,Z1357,Z1357⟩,⟨Z2184,Z6250,Z2184,Z2184⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7495 u52 52),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z747 u16 16),Z4847,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z6789 u16 16) u55 55) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z261,(R Z4020 u103 103),Z261,Z261⟩,⟨(R u24 Z1006 24),Z5006,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1763,Z5658,Z1763,Z1763⟩,⟨Z2522,(R (R Z7191 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4361,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z5162 u60 60) u124 124),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u40 Z1978 40),(R (R Z5866 u60 60) u124 124),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2939 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z557,Z4667,Z557,Z557⟩,⟨Z1392,Z5343,Z1392,Z1392⟩,⟨Z2218,(R (R Z6341 u16 16) u80 80),Z2218,Z2218⟩,⟨Z3351,(R Z7546 u52 52),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4881 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),Z5537,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),(R Z6847 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z288,(R (R Z4110 u60 60) u124 124),Z288,Z288⟩,⟨Z1042,Z5042,Z1042,Z1042⟩,⟨(R u40 Z1819 40),(R Z5717 u103 103),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2589 49),Z7248,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z472,Z4446,Z472,Z472⟩,⟨(R u93 Z1286 93),Z5210,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u40 Z2049 40) 56),Z6046,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R Z2995 u124 124),(R (R Z7450 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z580,Z4739,Z580,Z580⟩,⟨Z1415,Z5376,Z1415,Z1415⟩,⟨Z2240,Z6414,Z2240,Z2240⟩,⟨Z3417,(R (R Z7618 u52 52) u54 54),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3500,(R Z7753 u64 64),(R u65 Z29 65)⟩,⟨(R Z616 u80 80),Z4789,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1453,Z5424,Z1453,Z1453⟩,⟨Z2275,(R Z6578 u52 52),Z2275,Z2275⟩⟩,⟨⟨Z178,Z3850,Z178,Z178⟩,⟨Z936,Z4943,Z936,Z936⟩,⟨(R (R Z1653 u80 80) u88 88),Z5587,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2473,Z6950,Z2473,Z2473⟩⟩,⟨⟨Z323,Z4218,Z323,Z323⟩,⟨(R Z1143 u88 88),(R Z5094 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1865 u104 104),(R Z5766 u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7314 u52 52),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z506,(R Z4557 u103 103),Z506,Z506⟩,⟨Z1344,(R (R Z5274 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2164,(R Z6154 u55 55),Z2164,Z2164⟩,⟨(R Z3206 u125 125),(R (R (R (R Z7478 u16 16) u52 52) u64 64) u80 80),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R Z7820 u52 52),(R u65 Z62 65)⟩,⟨(R Z695 u16 16),Z4817,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),Z5462,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6755,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z194,Z3986,Z194,Z194⟩,⟨Z986,Z4979,Z986,Z986⟩,⟨Z1735,(R (R Z5622 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2509 113),(R Z7089 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u40 Z357 40),Z4306,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1196 u88 88),(R (R Z5135 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1956,(R Z5823 u103 103),Z1956,Z1956⟩,⟨(R Z2783 u120 120),(R (R Z7402 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z542,(R Z4625 u103 103),Z542,Z542⟩,⟨Z1362,(R (R Z5324 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2188,(R Z6270 u52 52),Z2188,Z2188⟩,⟨(R u127 Z3300 127),Z7513,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3647,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z768,Z4854,Z768,Z768⟩,⟨(R u93 Z1527 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),(R Z6800 u52 52),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z269,(R (R Z4040 u60 60) u124 124),Z269,Z269⟩,⟨Z1023,(R Z5013 u103 103),Z1023,Z1023⟩,⟨Z1787,Z5667,Z1787,Z1787⟩,⟨(R u113 Z2549 113),(R (R (R Z7196 u16 16) u52 52) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4378,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5170 u103 103),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u56 (R u40 Z2033 40) 56),Z5974,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R Z2969 u60 60),(R (R Z7437 u16 16) u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z561,(R (R Z4684 u60 60) u124 124),Z561,Z561⟩,⟨Z1400,Z5352,Z1400,Z1400⟩,⟨Z2224,Z6350,Z2224,Z2224⟩,⟨Z3357,(R (R Z7553 u52 52) u55 55),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨Z904,(R (R Z4895 u60 60) u124 124),Z904,Z904⟩,⟨(R u29 Z1565 29),Z5546,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,(R Z6863 u52 52),Z2382,Z2382⟩⟩,⟨⟨Z292,Z4115,Z292,Z292⟩,⟨(R u93 Z1077 93),(R (R Z5054 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1825 40),(R Z5727 u103 103),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2603 113),Z7275,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z486,Z4469,Z486,Z486⟩,⟨(R u93 Z1299 93),Z5230,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),Z6066,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3022 u60 60) u63 63),(R (R (R Z7455 u16 16) u52 52) u80 80),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4748 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1421,Z5384,Z1421,Z1421⟩,⟨Z2244,Z6438,Z2244,Z2244⟩,⟨Z3451,(R Z7624 u54 54),Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33390 ok33390)
