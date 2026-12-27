import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s27339 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 918828892922937388) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 7084324430306089467934) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 882790748243132424) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104664461525) (lf 114359276273686) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9597722763) (lf 13422362691) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025331) (lf 9150368781461153497132) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804653068487) (lf 882802294390292528) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389599329) (lf 8707691961886615994416) (lf 8389599329) (lf 8389599329))) (node (node (lf 7822230220957683957892) (lf 1116979577059786768) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417835) (lf 9298077843139431333934) (lf 417835) (lf 417835)) (node (lf 942181) (lf 6494001586253917896712) (lf 942181) (lf 942181)) (lf 3391803)) (node (node (lf 125905692565637) (lf 1135043453861691408) (lf 125905692565637) (lf 125905692565637)) (node (lf 1614019) (lf 9150593966940080570422) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 7231952416195958210572) (lf 1941613) (lf 1941613)) (lf 107212852920336))) (node (node (node (lf 1089541) (lf 11678277678) (lf 1089541) (lf 1089541)) (node (lf 131403519221927) (lf 7379508364282998194206) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323533) (lf 10403020812) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130775) (lf 8560081973902582349860) (lf 16712130775) (lf 16712130775))) (node (node (lf 95118293049477) (lf 14227767363) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239992635415) (lf 7896071249239915102252) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827037) (lf 13154607172) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 108863999754296) (lf 3326217) (lf 3326217))) (node (node (lf 1237141) (lf 918829986595848208) (lf 1237141) (lf 1237141)) (node (lf 4362575901) (lf 9150404814656219037748) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 7674674271766769500168) (lf 1990851) (lf 1990851)) (lf 3227975)) (node (node (lf 3825524773) (lf 9297933718055750565916) (lf 3825524773) (lf 3825524773)) (node (lf 8412670172896167502018) (lf 9150539929242110165056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9298226494919463764140) (lf 6493920524759159963662) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 116559171977232))) (node (node (node (lf 11074183301) (lf 954862087988478004) (lf 11074183301) (lf 11074183301)) (node (lf 3288719377) (lf 7822284265248361283614) (lf 3288719377) (lf 3288719377)) (node (lf 15101206733) (lf 747682760227078164) (lf 15101206733) (lf 15101206733)) (node (lf 66528440295481) (lf 135250937036836) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86871016292486) (lf 1135023662652096579) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651925158) (lf 8265105209906579554348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 15838961772) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 134153572876356) (lf 3473693) (lf 3473693))) (node (node (lf 10478164998020038606868) (lf 918834384642424848) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091053) (lf 8265060178308352278580) (lf 16980091053) (lf 16980091053)) (node (lf 15369543845) (lf 9003056017858387312648) (lf 15369543845) (lf 15369543845)) (lf 3359067)) (node (node (lf 7046897713) (lf 7084369465202851627036) (lf 7046897713) (lf 7046897713)) (node (lf 1646665) (lf 116561923440716) (lf 1646665) (lf 1646665)) (node (lf 15906709713) (lf 96766553096206) (lf 15906709713) (lf 15906709713)) (lf 864780749122306076))) (node (node (node (lf 10134610055) (lf 1135007169977540662) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 136350046027806) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 11007123492) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566573) (lf 107763280150566) (lf 8389566573) (lf 8389566573))) (node (node (lf 10035389073414974177288) (lf 918820090991050768) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12416639157) (lf 7527136368864564609070) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 6493893499862860808200) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 135255500439656) (lf 3391789) (lf 3391789))) (node (node (lf 1843359) (lf 1008916274136809488) (lf 1843359) (lf 1843359)) (node (lf 1564855) (lf 8265006136212335362102) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 6493992581253686394892) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 59926403915789) (lf 8265060165114212745244) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 136353804124246) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007157) (lf 91269397528596) (lf 2007157) (lf 2007157)) (lf 810737553727979550)))) (node (node (node (node (lf 1335429) (lf 1008900885470511148) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 8264916051025648255006) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 9127813128) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298276040563618513076) (lf 8707908120375079010326) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13624270987) (lf 13691543628) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 7822230229749414133804) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 1044931880975925296) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195139) (lf 8781532981377116962864) (lf 3195139) (lf 3195139))) (node (node (lf 10256777044238822162438) (lf 819749693805658128) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548459) (lf 136351119769646) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 1026919682161262724) (lf 7526983236581629083676) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 8265042170506912530496) (lf 1613893) (lf 1613893)) (node (lf 15906726093) (lf 8560117989505461846028) (lf 15906726093) (lf 15906726093)) (lf 95668450738192))) (node (node (node (lf 1409392645) (lf 1008901980485607470) (lf 1409392645) (lf 1409392645)) (node (lf 131404458745999) (lf 9150395795362336374814) (lf 131404458745999) (lf 131404458745999)) (node (lf 8117504253868195217548) (lf 1071933685383413772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905775308983) (lf 101166076067876) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 918820095354028164) (lf 15033172035) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407855638) (lf 7527172396562072010796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 936857584546742342) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 129754720993336) (lf 3244303) (lf 3244303))) (node (node (lf 1220745) (lf 1116988373152940048) (lf 1220745) (lf 1220745)) (node (lf 8389107765) (lf 105565196386356) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 107761266884616) (lf 7315693637) (lf 7315693637)) (lf 3457353)) (node (node (lf 3288653833) (lf 7822203199355556839452) (lf 3288653833) (lf 3288653833)) (node (lf 8412670172895966150788) (lf 9298276011418640646208) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943791) (lf 6789140487533087719438) (lf 16040943791) (lf 16040943791)) (lf 136350381572112))) (node (node (node (lf 1543577607) (lf 1135006073083625524) (lf 1543577607) (lf 1543577607)) (node (lf 35737416605713) (lf 7527172388865490616350) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430150867) (lf 738675561106538518) (lf 14430150867) (lf 14430150867)) (node (lf 8121032761) (lf 7231916401692590342182) (lf 8121032761) (lf 8121032761))) (node (node (lf 783713206178758790) (lf 1135024766928781398) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 9298167914032467279916) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 1099005862830047336) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 8707800060372300988486) (lf 3408159) (lf 3408159))) (node (node (lf 12684861581) (lf 1116992771199516688) (lf 12684861581) (lf 12684861581)) (node (lf 4362592311) (lf 136351522422836) (lf 4362592311) (lf 4362592311)) (node (lf 7986798663) (lf 6789041407241773760524) (lf 7986798663) (lf 7986798663)) (lf 3318163)) (node (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 138552156323916) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857723298000) (lf 101164599672846) (lf 130857723298000) (lf 130857723298000)) (lf 918841536836894748))) (node (node (node (lf 13355901063) (lf 12885450816) (lf 13355901063) (lf 13355901063)) (node (lf 31339638579237) (lf 9150548917749667250206) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364932) (lf 792724804284579878) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104597409980) (lf 114360350015526) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1543675923) (lf 1116978477548142608) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 8265006131814288850990) (lf 16711622839) (lf 16711622839)) (node (lf 15101321431) (lf 8559928836122088685576) (lf 15101321431) (lf 15101321431)) (node (lf 3359023) (lf 8781713156148537688168) (lf 3359023) (lf 3359023))) (node (node (lf 123158188507292) (lf 1008918473160097808) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581121) (lf 112162400469046) (lf 1581121) (lf 1581121)) (node (lf 16712016101) (lf 8560027917512914272268) (lf 16712016101) (lf 16712016101)) (lf 3309943)) (node (node (lf 90673421238059478307651596) (lf 123155772080156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 138555109113976) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727329169461) (lf 107762072190996) (lf 68727329169461) (lf 68727329169461)) (lf 918823944785068062)))) (node (node (node (node (lf 1335431) (lf 1135001675037114412) (lf 1335431) (lf 1335431)) (node (lf 61026049777679) (lf 7379481342685233922078) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 639588121155059724) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298276040562678857908) (lf 91270471270436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 24740957921293) (lf 1008918473160097859) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002839869819446395028) (lf 7084369473998944649260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778333) (lf 891813891691561016) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 127555160834096) (lf 3350935) (lf 3350935))) (node (node (lf 12282224791) (lf 11543085072) (lf 12282224791) (lf 12282224791)) (node (lf 1564827) (lf 9150548926545760272430) (lf 1564827) (lf 1564827)) (node (lf 1876131) (lf 6789194527430081380360) (lf 1876131) (lf 1876131)) (lf 3473729)) (node (node (lf 88859811120685952352403462) (lf 9297870667660967264284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 9150503900445091135552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676941) (lf 108861046964236) (lf 15906676941) (lf 15906676941)) (lf 100060054863888))) (node (node (node (lf 4630814725) (lf 1135002774548742190) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651726) (lf 100066161770526) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 792718756098211854) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781975) (lf 107763145932836) (lf 16577781975) (lf 16577781975))) (node (node (lf 918828892453707908) (lf 16644595832) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101717107859607) (lf 7896125292435443646508) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728667) (lf 1044943973456347206) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 8707908139066776682552) (lf 3457297) (lf 3457297))) (node (node (lf 237595) (lf 900818886352863248) (lf 237595) (lf 237595)) (node (lf 12953559221) (lf 9298023803242437673012) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 8560226073697495678984) (lf 16443580645) (lf 16443580645)) (lf 3211601)) (node (node (lf 7046750217) (lf 7084360458003596869660) (lf 7046750217) (lf 7046750217)) (node (lf 12027736550504384708614) (lf 9298077857433082495048) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943791) (lf 6789149494732342476814) (lf 16040943791) (lf 16040943791)) (lf 138551552344080))) (node (node (node (lf 4764852231) (lf 12214362166) (lf 4764852231) (lf 4764852231)) (node (lf 12953460911) (lf 112160789856286) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 936833944711200790) (lf 14430134419) (lf 14430134419)) (node (lf 136905641238713) (lf 8707655927592038826022) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 26939175854089) (lf 1135030264486920288) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362543159) (lf 8264952088618760306734) (lf 4362543159) (lf 4362543159)) (node (lf 16980386013) (lf 6051162634893771505672) (lf 16980386013) (lf 16980386013)) (node (lf 3522847) (lf 134153707094086) (lf 3522847) (lf 3522847))) (node (node (lf 10551960982613777399830) (lf 12885426192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 9150548929844295155764) (lf 4228309023) (lf 4228309023)) (node (lf 15638257863) (lf 6051198665889813790732) (lf 15638257863) (lf 15638257863)) (lf 3490145)) (node (node (lf 15772000427) (lf 8265006121918684200988) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 9150548943038434689100) (lf 44535120437257) (lf 44535120437257)) (node (lf 129757943038128) (lf 114358739402766) (lf 129757943038128) (lf 129757943038128)) (lf 1008913529384468508))) (node (node (node (lf 4899020805) (lf 963875884313002048) (lf 4899020805) (lf 4899020805)) (node (lf 64325255864357) (lf 6715398563727063498796) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 891803996086911014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577847519) (lf 130853024677926) (lf 16577847519) (lf 16577847519))) (node (node (lf 46731190509587) (lf 810734797835190288) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711688377) (lf 109962840309806) (lf 16711688377) (lf 16711688377)) (node (lf 1826975) (lf 82472499068936) (lf 1826975) (lf 1826975)) (lf 3391797)) (node (node (lf 1368227) (lf 14362001424) (lf 1368227) (lf 1368227)) (node (lf 12953559225) (lf 9298077847537477845046) (lf 12953559225) (lf 12953559225)) (node (lf 1925227) (lf 7674593209172499939340) (lf 1925227) (lf 1925227)) (lf 3391869)) (node (node (lf 97318390243469) (lf 9150539909450900865052) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 9298167937122211463254) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104664576213) (lf 7305649325995941199894) (lf 139104664576213) (lf 139104664576213)) (lf 963857187447791646)))) (node (node (node (node (lf 1597579) (lf 864786796906020910) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169870) (lf 8264925058224903012382) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 828747552983023628) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130803) (lf 6789194542823244169252) (lf 16712130803) (lf 16712130803))) (node (node (lf 81000834017446539126980612) (lf 1135019267223158860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772796967) (lf 9150404810258172526636) (lf 31339772796967) (lf 31339772796967)) (node (lf 778323) (lf 1044936279022436408) (lf 778323) (lf 778323)) (node (lf 3547567) (lf 135251742343216) (lf 3547567) (lf 3547567))) (node (node (lf 118208171532435) (lf 1135001672419213328) (lf 118208171532435) (lf 118208171532435)) (node (lf 855787295240175770) (lf 9298276001523035996206) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1892515) (lf 8560081958509419560968) (lf 1892515) (lf 1892515)) (lf 3195205)) (node (node (lf 1035923583015338118) (lf 94568469331996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377215173) (lf 123158187999296) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906480301) (lf 129751768203276) (lf 15906480301) (lf 15906480301)) (lf 112163272884240))) (node (node (node (lf 13221568645) (lf 864790088998453300) (lf 13221568645) (lf 13221568645)) (node (lf 3288719405) (lf 9297978755151535980574) (lf 3288719405) (lf 3288719405)) (node (lf 53331750363153) (lf 10403037198) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 127554355527716) (lf 2039929) (lf 2039929))) (node (node (lf 25840603750411) (lf 1008922871206674499) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015642742935) (lf 123156845821996) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 1071971070926241872) (lf 6510321749) (lf 6510321749)) (node (lf 3293463) (lf 8707800059272789360708) (lf 3293463) (lf 3293463))) (node (node (lf 1269907) (lf 1116991671687872528) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 8265042163909842763828) (lf 12685058221) (lf 12685058221)) (node (lf 15906676933) (lf 130851011411976) (lf 15906676933) (lf 15906676933)) (lf 3359063)) (node (node (lf 3825508361) (lf 7896017197248293535772) (lf 3825508361) (lf 3825508361)) (node (lf 963880284776317062) (lf 138551887888456) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960177) (lf 9076545759876487626766) (lf 16040960177) (lf 16040960177)) (lf 783715955829489692))) (node (node (node (lf 9597689991) (lf 1008913531129298998) (lf 9597689991) (lf 9597689991)) (node (lf 3691421747) (lf 9298077834343338311710) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262509879364) (lf 792723704772952100) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905708339384) (lf 101166210285606) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 44531361882121) (lf 783712100156669968) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023605) (lf 8264961095818015064110) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832803997) (lf 76974940848136) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 134154378182736) (lf 3309863) (lf 3309863))) (node (node (lf 1302685) (lf 1135012667535654928) (lf 1302685) (lf 1302685)) (node (lf 12953575583) (lf 7379562420672666271798) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 8559955859918876213260) (lf 16040911015) (lf 16040911015)) (lf 3309929)) (node (node (lf 1417261) (lf 109961632350236) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 123159530176596) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577880275) (lf 134149948997646) (lf 16577880275) (lf 16577880275)) (lf 1134992876326379548))) (node (node (node (lf 13490004101) (lf 1135014321366990912) (lf 13490004101) (lf 13490004101)) (node (lf 93091568025198314593337380) (lf 95669054717996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672326) (lf 1062940781927301158) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16510730430) (lf 7231952435987167510576) (lf 16510730430) (lf 16510730430))) (node (node (lf 12147990677) (lf 918821190502694928) (lf 12147990677) (lf 12147990677)) (node (lf 1007677) (lf 112161863598126) (lf 1007677) (lf 1007677)) (node (lf 15101305041) (lf 90169080578056) (lf 15101305041) (lf 15101305041)) (lf 3424567)) (node (node (lf 3557138469) (lf 1008922871206674448) (lf 3557138469) (lf 3557138469)) (node (lf 565315) (lf 138550679928886) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 7674638245168773726220) (lf 15906726059) (lf 15906726059)) (lf 3506557)) (node (node (lf 6936768500368374268044) (lf 9150593952646429409308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 738675560167014408) (lf 15772262603) (lf 15772262603)) (node (lf 139104933028021) (lf 96767089967126) (lf 139104933028021) (lf 139104933028021)) (lf 878297596391964716))))) (node (node (node (node (node (lf 1106053) (lf 918841537910636588) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488437388) (lf 7379472335485979164702) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 891797947497889800) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664461493) (lf 127553416003606) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11476770955) (lf 13423370312) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573477) (lf 7084360466799689891884) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 891809493645049904) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389599297) (lf 9002839867066505691184) (lf 8389599297) (lf 8389599297))) (node (node (lf 1237015) (lf 1134993975837704208) (lf 1237015) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 116559910174766) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 827459) (lf 6789149491433807593480) (lf 827459) (lf 827459)) (lf 3440955)) (node (node (lf 810742502000967812) (lf 6346391615862070296604) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630403) (lf 9298167919530025418806) (lf 1630403) (lf 1630403)) (node (lf 68726792233005) (lf 7305739392490930634764) (lf 68726792233005) (lf 68726792233005)) (lf 89620801110032))) (node (node (node (lf 872488965) (lf 13087653934) (lf 872488965) (lf 872488965)) (node (lf 131403519221903) (lf 98966650126366) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629957) (lf 1044920335097200652) (lf 130306960629957) (lf 130306960629957)) (node (lf 16712130743) (lf 8707655926492527198244) (lf 16712130743) (lf 16712130743))) (node (node (lf 112711552835717) (lf 14362001475) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633159703) (lf 8265006130714777223212) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 13154345028) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 114361557975096) (lf 3195149) (lf 3195149))) (node (node (lf 10134659209) (lf 11677319184) (lf 10134659209) (lf 10134659209)) (node (lf 8389140541) (lf 9297978767246163886132) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 101164197019656) (lf 1990819) (lf 1990819)) (lf 3260743)) (node (node (lf 2617548809) (lf 6715398554930970476572) (lf 2617548809) (lf 2617548809)) (node (lf 7822338331541218279556) (lf 9298113881832055013440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 6124994650483552600078) (lf 1957999) (lf 1957999)) (lf 117658683621392))) (node (node (node (lf 13221666949) (lf 1008913530995081268) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622097) (lf 8265006123018195828766) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101206729) (lf 936833944576983060) (lf 15101206729) (lf 15101206729)) (node (lf 8121131113) (lf 8707908128071660404772) (lf 8121131113) (lf 8121131113))) (node (node (lf 95667109314694) (lf 1135023667417153620) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925142) (lf 9150548925446248644652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 16375832692) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 135253084520516) (lf 3490077) (lf 3490077))) (node (node (lf 10478164998020038606860) (lf 12214255632) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091037) (lf 9150503893848021368884) (lf 16980091037) (lf 16980091037)) (node (lf 1892455) (lf 6051171644292049518604) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 7046832137) (lf 100066027552796) (lf 7046832137) (lf 7046832137)) (node (lf 44535120453701) (lf 117661435084876) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709681) (lf 8560081961807954444302) (lf 15906709681) (lf 15906709681)) (lf 900809546141335580))) (node (node (node (lf 11208351879) (lf 900825483422752832) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 138549069316126) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 1044925283906158628) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852565098911132447113276) (lf 8707745999584586399782) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10035389090457605750796) (lf 10469212176) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 136901614297269) (lf 105564793733166) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510338135) (lf 6789041405042750504968) (lf 6510338135) (lf 6510338135)) (node (lf 3440941) (lf 134156257230956) (lf 3440941) (lf 3440941))) (node (node (lf 1581213) (lf 1135017065582231568) (lf 1581213) (lf 1581213)) (node (lf 12819226783) (lf 9298023804341949300790) (lf 12819226783) (lf 12819226783)) (node (lf 13282196222757368004680) (lf 6789140486433576091660) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342703)) (node (node (lf 90671650296583557193433100) (lf 9150503880653881835548) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147913) (lf 138552827412566) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727597867093) (lf 96766955749396) (lf 68727597867093) (lf 68727597867093)) (lf 819744752982736926)))) (node (node (node (node (lf 1597573) (lf 1008900880973979692) (lf 1597573) (lf 1597573)) (node (lf 61026184060967) (lf 9150359766565317345310) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 1044920334828765192) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298276040563618382004) (lf 6494001601647080685604) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7453250302387237781643) (lf 13690830915) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 8264952087519248678956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 1062946279485440048) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3219847) (lf 108863462883376) (lf 3219847) (lf 3219847))) (node (node (lf 10671546515) (lf 864785690750451728) (lf 10671546515) (lf 10671546515)) (node (lf 1548443) (lf 138550143057966) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 8560036922513145774088) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 8412526040113556504708) (lf 86871887822876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 112163071557696) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726061) (lf 8707691942095406694412) (lf 15906726061) (lf 15906726061)) (lf 107214061027344))) (node (node (node (lf 4630618117) (lf 1008913530592428078) (lf 4630618117) (lf 4630618117)) (node (lf 7010555477762724118670) (lf 9297969747952281223198) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 738675560569667598) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880279) (lf 8560118002699601379364) (lf 16577880279) (lf 16577880279))) (node (node (lf 918828891447050372) (lf 15033983072) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730988573316399126) (lf 8265042159511796252716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827019) (lf 13288824902) (lf 1827019) (lf 1827019)) (node (lf 3326223) (lf 130854232637496) (lf 3326223) (lf 3326223))) (node (node (lf 1515669) (lf 1135002771930857488) (lf 1515669) (lf 1515669)) (node (lf 4094009373) (lf 7822284277342989189172) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 8707745983091911983112) (lf 7852564549) (lf 7852564549)) (lf 3457357)) (node (node (lf 7046832167) (lf 7895990175650529263644) (lf 7046832167) (lf 7046832167)) (node (lf 1630279) (lf 112163608428616) (lf 1630279) (lf 1630279)) (node (lf 1958119) (lf 90169483231246) (lf 1958119) (lf 1958119)) (lf 136347495456784))) (node (node (node (lf 2617319431) (lf 864791194952532022) (lf 2617319431) (lf 2617319431)) (node (lf 4362477585) (lf 109961766567966) (lf 4362477585) (lf 4362477585)) (node (lf 16309199059) (lf 747682760361295894) (lf 16309199059) (lf 16309199059)) (node (lf 136905775554793) (lf 7674638259462424887334) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9346855575561) (lf 1117015860944044099) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558581) (lf 9298276000423524368428) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369885) (lf 1108013062084804712) (lf 8389369885) (lf 8389369885)) (node (lf 3440927) (lf 127556637229126) (lf 3440927) (lf 3440927))) (node (node (lf 8117414155484147122316) (lf 1135007169977434128) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 138550545711156) (lf 4362592303) (lf 4362592303)) (node (lf 6912794663) (lf 7674485122781442850828) (lf 6912794663) (lf 6912794663)) (lf 3375457)) (node (node (lf 3154485291) (lf 9297978754052024352796) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 8265096220299510841420) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857723297968) (lf 8560117990604973473806) (lf 130857723297968) (lf 130857723297968)) (lf 10940022812))) (node (node (node (lf 13356032135) (lf 13087801408) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579221) (lf 9150593953745941037086) (lf 31339638579221) (lf 31339638579221)) (node (lf 990909030104334484) (lf 792724802137096230) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104597278908) (lf 8560226090190170095654) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 12013707411) (lf 1134992876326060048) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 9150449847353957941294) (lf 12953526453) (lf 12953526453)) (node (lf 1843423) (lf 8707502788712033533960) (lf 1843423) (lf 1843423)) (lf 3408175)) (node (node (lf 303139) (lf 1117004865827602448) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 7896125297933001785398) (lf 4362543153) (lf 4362543153)) (node (lf 15638241481) (lf 9002749775282748817420) (lf 15638241481) (lf 15638241481)) (lf 3449251)) (node (node (lf 90673421238059478307602444) (lf 136349911810076) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035209) (lf 9150548947436481200212) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104933028083) (lf 127553281785876) (lf 139104933028083) (lf 139104933028083)) (lf 10940039198)))) (node (node (node (node (lf 1597575) (lf 1135014320024813612) (lf 1597575) (lf 1597575)) (node (lf 91276186993368266130636814) (lf 7527055295275178770462) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724082885) (lf 738675560435449868) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 8560036937906308562980) (lf 2023543) (lf 2023543))) (node (node (lf 42333143965709) (lf 1008918479804039244) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857884217955877012) (lf 7527091331768779194412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 891813889544077368) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 129754184122416) (lf 3449251) (lf 3449251))) (node (node (lf 14429708439) (lf 954857684640038928) (lf 14429708439) (lf 14429708439)) (node (lf 1466539) (lf 9298122879135705120814) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 7231916385199915925512) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 127005875364007) (lf 7084324429206577840156) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 9298077853035035983936) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676909) (lf 8560181039900245147660) (lf 15906676909) (lf 15906676909)) (lf 105564055535632))) (node (node (node (lf 9463472261) (lf 1135014320159031342) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715618958) (lf 7896026205547059920926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 828747553117241358) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 108862657576996) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 8265060173910305767468) (lf 135802102669479) (lf 135802102669479)) (node (lf 1663131) (lf 13959913552) (lf 1663131) (lf 1663131)) (node (lf 3490065) (lf 9003056044246666379320) (lf 3490065) (lf 3490065))) (node (node (lf 253979) (lf 918833285130780688) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 7527172400960118521908) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 8707800026287440527368) (lf 15638241477) (lf 15638241477)) (lf 3244369)) (node (node (lf 3825606693) (lf 7527082315773431414812) (lf 3825606693) (lf 3825606693)) (node (lf 127008023060679) (lf 117661166649416) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911023) (lf 91268994875406) (lf 16040911023) (lf 16040911023)) (lf 878288799225069596))) (node (node (node (lf 2617434119) (lf 13087719478) (lf 2617434119) (lf 2617434119)) (node (lf 12953460909) (lf 7822338308443889827870) (lf 12953460909) (lf 12953460909)) (node (lf 8929188018558074372242) (lf 10403102742) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905708437736) (lf 9002803832771928522790) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 44531361898505) (lf 1135043456478969976) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524816023607) (lf 7084369475098456277038) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304989) (lf 6124949611188743929864) (lf 15101304989) (lf 15101304989)) (node (lf 3326245) (lf 127557308317776) (lf 3326245) (lf 3326245))) (node (node (lf 10551960982613777399822) (lf 954868679756480528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 9150593965840568942644) (lf 4228243487) (lf 4228243487)) (node (lf 15638257831) (lf 6493920523659648335884) (lf 15638257831) (lf 15638257831)) (lf 3514795)) (node (node (lf 11745452171) (lf 9150449837458353291292) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 9150593979034708475980) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577896691) (lf 127552879132686) (lf 16577896691) (lf 16577896691)) (lf 1116982328255512604))) (node (node (node (lf 4899086345) (lf 1008911876090257472) (lf 4899086345) (lf 4899086345)) (node (lf 64325255864341) (lf 7084333445201925619756) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 936839992360697894) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577847487) (lf 135251071254566) (lf 16577847487) (lf 16577847487))) (node (node (lf 46732801187861) (lf 819741997224149008) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116998273120780468) (lf 7822320302841473335342) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843297) (lf 6125057697579801018376) (lf 1843297) (lf 1843297)) (lf 3424565)) (node (node (lf 1400995) (lf 15033171984) (lf 1400995) (lf 1400995)) (node (lf 12953559217) (lf 116560447045686) (lf 12953559217) (lf 12953559217)) (node (lf 7449976939) (lf 91268860657676) (lf 7449976939) (lf 7449976939)) (lf 3416479)) (node (node (lf 130304007577765) (lf 9298113862040845713436) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044945627757707400) (lf 9298276029010826690656) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104664576181) (lf 90170020102166) (lf 139104664576181) (lf 139104664576181)) (lf 963877533244899358)))) (node (node (node (node (lf 1335443) (lf 864786790463569966) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122137102) (lf 9150368773764572102686) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886871693) (lf 882790748511567884) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905775538391) (lf 7231916400593078714404) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 95118293049483) (lf 1135019264605519939) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772698647) (lf 7527136367765052981292) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 891820488761327684) (lf 778315) (lf 778315)) (node (lf 3178761) (lf 8707908134668730171440) (lf 3178761) (lf 3178761))) (node (node (lf 118209782145171) (lf 819750793317302288) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 7527091336166825705524) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 8707655911099364409352) (lf 1990891) (lf 1990891)) (lf 3227973)) (node (node (lf 1035927981061849222) (lf 7895981168451274506268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907571875973) (lf 136352327729216) (lf 125907571875973) (lf 125907571875973)) (node (lf 139104127590605) (lf 134149814779916) (lf 139104127590605) (lf 139104127590605)) (lf 1335312))) (node (node (node (lf 10000375941) (lf 12080930868) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622125) (lf 7379562407478526738462) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513254010118275088) (lf 9530466318) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8121147509) (lf 129753378816036) (lf 8121147509) (lf 8121147509))) (node (node (lf 9961448974183116652550) (lf 1117009266760155220) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802505322663) (lf 136350985551916) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321741) (lf 1098992668690514000) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 127556503011396) (lf 3375389) (lf 3375389))) (node (node (lf 1269899) (lf 1135006070465789968) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 112162266251316) (lf 12685058205) (lf 12685058205)) (node (lf 15906676901) (lf 134149546344456) (lf 15906676901) (lf 15906676901)) (lf 3408215)) (node (node (lf 7046897701) (lf 8264952078723155656732) (lf 7046897701) (lf 7046897701)) (node (lf 1035937878814244998) (lf 8265096218100487585864) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927441) (lf 6789194530728616263694) (lf 16040927441) (lf 16040927441)) (lf 878297595318222876))) (node (node (node (lf 10134560903) (lf 1116992774085738550) (lf 10134560903) (lf 10134560903)) (node (lf 12282405043) (lf 116558836432926) (lf 12282405043) (lf 12282405043)) (node (lf 12544200348022960848916) (lf 828752501791981604) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905574121656) (lf 8560118003799113007142) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 44533509398541) (lf 810733698323546128) (lf 44533509398541) (lf 44533509398541)) (node (lf 8120639541) (lf 9150404811357684154414) (lf 8120639541) (lf 8120639541)) (node (lf 16980353229) (lf 8559919828922833928200) (lf 16980353229) (lf 16980353229)) (node (lf 3326247) (lf 135253889826896) (lf 3326247) (lf 3326247))) (node (node (lf 12953313437) (lf 918844280247222288) (lf 12953313437) (lf 12953313437)) (node (lf 1581247) (lf 7527136373262611120182) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 7674521151578461880332) (lf 16577781959) (lf 16577781959)) (lf 3342701)) (node (node (lf 26941055082509) (lf 112160655638556) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 136353669906516) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577880243) (lf 8707908115977032499214) (lf 16577880243) (lf 16577880243)) (lf 1135014318951071772))) (node (node (node (lf 109960357789828) (lf 918844280247222307) (lf 109960357789828) (lf 109960357789828)) (node (lf 93091568025198314593337364) (lf 7822203208151649861676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12617996332616565440534) (lf 1071947981182058534) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16510599358) (lf 7674674293757002055728) (lf 16510599358) (lf 16510599358))) (node (node (lf 14295474325) (lf 10603446288) (lf 14295474325) (lf 14295474325)) (node (lf 516147) (lf 7822338317239982850094) (lf 516147) (lf 516147)) (node (lf 123709958095056) (lf 8560027915313891016712) (lf 123709958095056) (lf 123709958095056)) (lf 3473719)) (node (node (lf 88255274414894044026257412) (lf 1117009263874179088) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 8265096208204882935862) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 96766418878476) (lf 16040943819) (lf 16040943819)) (lf 3539325)) (node (node (lf 8707709976289488486564) (lf 9298167905236374257692) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 747682759421771784) (lf 13758980235) (lf 13758980235)) (node (lf 136905641205973) (lf 101165136543766) (lf 136905641205973) (lf 136905641205973)) (lf 810742501865848876))))) (node (node (node (node (node (lf 1138821) (lf 11544059948) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 7527046288075924013086) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 936833943771676680) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104664330421) (lf 129752439291926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13624254603) (lf 1008916280780783688) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 7527082324569524437036) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 936845489918836784) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389402689) (lf 107763951239216) (lf 8389402689) (lf 8389402689))) (node (node (lf 47832447049751) (lf 783720896249823248) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 117659421818926) (lf 1564861) (lf 1564861)) (node (lf 843811) (lf 7231871349203642138632) (lf 843811) (lf 843811)) (lf 3473723)) (node (node (lf 1026919682631049378) (lf 6420178592157042720796) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663171) (lf 9298276005921082507318) (lf 1663171) (lf 1663171)) (node (lf 13429788191944845590572) (lf 7674674273965792755724) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 94568939094032))) (node (node (node (lf 2483101701) (lf 954870335063883822) (lf 2483101701) (lf 2483101701)) (node (lf 96218744414351) (lf 7822230222052832739358) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 1062934733606715404) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905775440087) (lf 9002803831672416895012) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 112711552966797) (lf 14362894422) (lf 112711552966797) (lf 112711552966797)) (node (lf 93694038668630720082395158) (lf 9150449846254446313516) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 1044942876092203076) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 8560226100085774745656) (lf 3244301) (lf 3244301))) (node (node (lf 1237129) (lf 954858784151683088) (lf 1237129) (lf 1237129)) (node (lf 4094074925) (lf 7379562419573154644020) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 8560117987306438590472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293511)) (node (node (lf 7046750245) (lf 7084333436405832597532) (lf 7046750245) (lf 7046750245)) (node (lf 8412634141899923931268) (lf 9150593972437638709312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1648378493627318318) (lf 6125057700878335901710) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 123156241842192))) (node (node (node (lf 13221798021) (lf 1116991674574110772) (lf 13221798021) (lf 13221798021)) (node (lf 4362477613) (lf 9150449838557864919070) (lf 4362477613) (lf 4362477613)) (node (lf 123159329734856) (lf 10403086356) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121131065) (lf 9003056033251550101540) (lf 8121131065) (lf 8121131065))) (node (node (lf 95668115988618) (lf 1008923970718318659) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076626847213796245654) (lf 9298122878036193493036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820701) (lf 16509788278) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 8707908145663846449220) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663780156267462668) (lf 954863182198259728) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9298023808193998979228) (lf 117659824472116) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7047274567) (lf 6124958620587021942796) (lf 7047274567) (lf 7047274567)) (lf 3440987)) (node (node (lf 7046897673) (lf 7896026204447548293148) (lf 7046897673) (lf 7046897673)) (node (lf 57729259987013) (lf 123158993305676) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906513073) (lf 9002803819577788989454) (lf 15906513073) (lf 15906513073)) (lf 918823944650850332))) (node (node (node (lf 13355835527) (lf 918839882200670272) (lf 13355835527) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 9298113863140357341214) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 1062939682415673380) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664527037) (lf 108862791794726) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10035389090457605750792) (lf 954848888546885648) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953526455) (lf 7822284274044454305838) (lf 12953526455) (lf 12953526455)) (node (lf 6510338079) (lf 7674485120582419595272) (lf 6510338079) (lf 6510338079)) (node (lf 3457325) (lf 135255768875116) (lf 3457325) (lf 3457325))) (node (node (lf 1843357) (lf 13690830864) (lf 1843357) (lf 1843357)) (node (lf 1564847) (lf 109963377180726) (lf 1564847) (lf 1564847)) (node (lf 16712016103) (lf 7231862344203410636812) (lf 16712016103) (lf 16712016103)) (lf 3482023)) (node (node (lf 90673421238059478307651620) (lf 9298077833243826683932) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035269) (lf 136354475212896) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727597867061) (lf 9002803822876323872788) (lf 68727597867061) (lf 68727597867061)) (lf 864780749256523806)))) (node (node (node (node (lf 1138823) (lf 1008913530458210348) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 6715398556030482104350) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344237589254090412032012) (lf 1071941932593037320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150688575524852891828) (lf 6789149506826970382372) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1155085) (lf 13691805772) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 9150395803058917769260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553853078) (lf 1071953478740197424) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260675) (lf 114361021104176) (lf 3260675) (lf 3260675))) (node (node (lf 14429642899) (lf 900814488306286608) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 8265096203806836424750) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 8707610875103090622472) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 1368103) (lf 8264852999531353325596) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 7822338327135587500096) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307900154029) (lf 107761535320076) (lf 130307900154029) (lf 130307900154029)) (lf 98966985670672))) (node (node (node (lf 2483200005) (lf 1116988376039227438) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715651750) (lf 7084369466302363254814) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 747682759824424974) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880247) (lf 8707691955289546227748) (lf 16577880247) (lf 16577880247))) (node (node (lf 918828892453707914) (lf 16644333688) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802102669491) (lf 112161729380396) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826971) (lf 13288562758) (lf 1826971) (lf 1826971)) (node (lf 3375377) (lf 134152767569976) (lf 3375377) (lf 3375377))) (node (node (lf 1515657) (lf 819754091852234768) (lf 1515657) (lf 1515657)) (node (lf 8389107757) (lf 8265006135112823734324) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 108860778528776) (lf 6778560549) (lf 6778560549)) (lf 3490125)) (node (node (lf 3825524745) (lf 8264925057125391384604) (lf 3825524745) (lf 3825524745)) (node (lf 12027736542807803314182) (lf 8265060189303468556360) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911023) (lf 8560027918612425900046) (lf 16040911023) (lf 16040911023)) (lf 138549404860432))) (node (node (node (lf 4764803079) (lf 864791188510081078) (lf 4764803079) (lf 4764803079)) (node (lf 106114751783085) (lf 7822320294045380313118) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 792718756635082774) (lf 14295916691) (lf 14295916691)) (node (lf 136905775554745) (lf 96768163708966) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 26939175854093) (lf 1135030262339436640) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655861) (lf 7379508373079091216430) (lf 3825655861) (lf 3825655861)) (node (lf 15101305045) (lf 5239505895649074839560) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 129755660517446) (lf 3473695) (lf 3473695))) (node (node (lf 1302559) (lf 900825483422728208) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 8265096207105371308084) (lf 4362592287) (lf 4362592287)) (node (lf 16040927463) (lf 78074720927756) (lf 16040927463) (lf 16040927463)) (lf 3408225)) (node (node (lf 11745468587) (lf 105563585773596) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 9150539935839179931724) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857723101360) (lf 107761669537806) (lf 130857723101360) (lf 130857723101360)) (lf 10469531676))) (node (node (node (lf 7305658333200028598407) (lf 954868685058244672) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 29140480991253) (lf 9298167906335885885470) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364884) (lf 828753601303609382) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104060407996) (lf 127554489745446) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 7748434236364146507923) (lf 774706000279355408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 9298023799943902789678) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827031) (lf 9002650693891923230728) (lf 1827031) (lf 1827031)) (lf 3457327)) (node (node (lf 319523) (lf 1135019264605519888) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 8265060179407863906358) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16712016073) (lf 6494001588452941152268) (lf 16712016073) (lf 16712016073)) (lf 3187075)) (node (node (lf 97318390292621) (lf 138548935098396) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044949476249747652) (lf 9150593983432754987092) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905641320661) (lf 129752305074196) (lf 136905641320661) (lf 136905641320661)) (lf 10603749406)))) (node (node (node (node (lf 1204363) (lf 810743601377476654) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169894) (lf 95668115193886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323595) (lf 747682759690207244) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528440148023) (lf 8707610890496253411364) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 42334217707533) (lf 1117004868713644108) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424645268) (lf 100067101294636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 936849887965347896) (lf 761931) (lf 761931)) (node (lf 3482023) (lf 130853695766576) (lf 3482023) (lf 3482023))) (node (node (lf 14429642887) (lf 1008900880973791248) (lf 14429642887) (lf 14429642887)) (node (lf 1466523) (lf 9150593962542034059310) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 7674638242969750470664) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 819750800901554310) (lf 7379472334386467536924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840344261) (lf 116561118134336) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980484301) (lf 114358605185036) (lf 16980484301) (lf 16980484301)) (lf 105557613084688))) (node (node (node (lf 10000343173) (lf 819754099167117364) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 8264961087021922041886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388905489) (lf 882790748645785614) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577650871) (lf 8781541981979301953572) (lf 16577650871) (lf 16577650871))) (node (node (lf 17043571204107) (lf 16912449603) (lf 17043571204107) (lf 17043571204107)) (node (lf 100617327796375) (lf 9150503889449974857772) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920077649821850) (lf 13959651408) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3162391) (lf 108864805060676) (lf 3162391) (lf 3162391))) (node (node (lf 1286299) (lf 12080021520) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 109963242962996) (lf 12953559197) (lf 12953559197)) (node (lf 15638241445) (lf 127552476479496) (lf 15638241445) (lf 15638241445)) (lf 3424597)) (node (node (lf 3288637449) (lf 98966515908636) (lf 3288637449) (lf 3288637449)) (node (lf 118210990497927) (lf 123158724870216) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960233) (lf 8560036925811680657422) (lf 16040960233) (lf 16040960233)) (lf 774708756574732316))) (node (node (node (lf 4764917767) (lf 954863187500105782) (lf 4764917767) (lf 4764917767)) (node (lf 105564995961004) (lf 8265060166213724373022) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 1044920335768289302) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933496) (lf 7231952430489609371686) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 44533509398543) (lf 1135043453861691459) (lf 44533509398543) (lf 44533509398543)) (node (lf 8120639543) (lf 100067235512366) (lf 8120639543) (lf 8120639543)) (node (lf 14832804045) (lf 6493884492663606050824) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 129756331606096) (lf 3211559) (lf 3211559))) (node (node (lf 12819095695) (lf 1008911876090232848) (lf 12819095695) (lf 12819095695)) (node (lf 12953575607) (lf 9298167918430513791028) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 6789068428839538032652) (lf 16577847527) (lf 16577847527)) (lf 3539297)) (node (node (lf 15772016811) (lf 9298023790048298139676) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 9298167931624653324364) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443662547) (lf 129751902421006) (lf 16443662547) (lf 16443662547)) (lf 1116978477548462108))) (node (node (node (lf 9740205138888510980100) (lf 1116998268757762112) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987297813) (lf 7379481350381815316524) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 11141341222) (lf 1761367) (lf 1761367)) (node (lf 16577716415) (lf 8707908129171172032550) (lf 16577716415) (lf 16577716415))) (node (node (lf 12147925139) (lf 864777994168942608) (lf 12147925139) (lf 12147925139)) (node (lf 499763) (lf 8265042160611307880494) (lf 499763) (lf 499763)) (node (lf 1585320401457348688) (lf 6493992579054663139336) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506485)) (node (node (lf 1466531) (lf 16643981328) (lf 1466531) (lf 1466531)) (node (lf 12953526449) (lf 123157516910646) (lf 12953526449) (lf 12953526449)) (node (lf 16040960235) (lf 8560036924712169029644) (lf 16040960235) (lf 16040960235)) (lf 3441021)) (node (node (lf 103915728511117) (lf 8265105201110486532124) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747592) (lf 698134917183275016) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104933028069) (lf 9076536757075279380502) (lf 139104933028069) (lf 139104933028069)) (lf 1134993975838007326)))) (node (node (node (node (lf 1597587) (lf 918829992434565166) (lf 1597587) (lf 1597587)) (node (lf 97318524510375) (lf 9297942726354516951070) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323589) (lf 891797947766325260) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905775538359) (lf 7305703376888051138596) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 112710479093899) (lf 1135019269370642508) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508519) (lf 105564659515436) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007711) (lf 936856485035114564) (lf 1007711) (lf 1007711)) (node (lf 3211529) (lf 9003056039848619868208) (lf 3211529) (lf 3211529))) (node (node (lf 118208171532423) (lf 864786790262095888) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 100067638165556) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 9002803816279254106120) (lf 1925315) (lf 1925315)) (lf 3162439)) (node (node (lf 8486322024707295297670) (lf 8264916049926136627228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 138551351017536) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127590573) (lf 8707908114877520871436) (lf 139104127590573) (lf 139104127590573)) (lf 548880))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (node (lf 26941189365777) (lf 7527136360068471586846) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085556937) (lf 1044920335231418382) (lf 123709085556937) (lf 123709085556937)) (node (lf 66528440393833) (lf 130852890460196) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9961448981879765196806) (lf 1117009263874179139) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 135801968320663) (lf 138550008840236) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 1107999867945271376) (lf 8389402717) (lf 8389402717)) (node (lf 3391773) (lf 129755526299716) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 864791188308672528) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 7822338320538517733428) (lf 16980091061) (lf 16980091061)) (node (lf 16443547845) (lf 135249057988616) (lf 16443547845) (lf 16443547845)) (lf 3424599)) (node (node (lf 7046733833) (lf 9150395794262824747036) (lf 7046733833) (lf 7046733833)) (node (lf 8486466154191170060422) (lf 9150593976835685220424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927409) (lf 7231916388498450808846) (lf 16040927409) (lf 16040927409)) (lf 878300893853155356))) (node (node (node (lf 11208302727) (lf 1116992771199623222) (lf 11208302727) (lf 11208302727)) (node (lf 12148170899) (lf 117658348077086) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879316) (lf 882795697320525860) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1024123) (lf 8707691956389057855526) (lf 1024123) (lf 1024123))) (node (node (lf 44533509398537) (lf 864776894657298448) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120705081) (lf 9297978763947629002798) (lf 8120705081) (lf 8120705081)) (node (lf 14832738461) (lf 6051171642093026263048) (lf 14832738461) (lf 14832738461)) (node (lf 3457321) (lf 129757942218856) (lf 3457321) (lf 3457321))) (node (node (lf 15100797085) (lf 13422362640) (lf 15100797085) (lf 15100797085)) (node (lf 12819292335) (lf 105565330604086) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 82472767504396) (lf 16577781927) (lf 16577781927)) (lf 3162479)) (node (node (lf 59926672416805) (lf 7822338307344378200092) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 138552693194836) (lf 110514274869385) (lf 110514274869385)) (node (lf 16309182643) (lf 90169885884436) (lf 16309182643) (lf 16309182643)) (lf 774708756708950046))) (node (node (node (lf 1138699) (lf 918844288233209928) (lf 1138699) (lf 1138699)) (node (lf 93091568025196665124454420) (lf 7895990184446622285868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104422856248672278) (lf 1098969578946330662) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 15973728446) (lf 101166881374256) (lf 15973728446) (lf 15973728446))) (node (node (lf 12147925125) (lf 954849988058529808) (lf 12147925125) (lf 12147925125)) (node (lf 516139) (lf 8265060175009817395246) (lf 516139) (lf 516139)) (node (lf 843877) (lf 8707601867903835865096) (lf 843877) (lf 843877)) (lf 3506487)) (node (node (lf 99517413499013) (lf 1117015860944044048) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 8265105215404137693238) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 8560081960708442816524) (lf 16040943787) (lf 16040943787)) (lf 3383707)) (node (node (lf 8707655931444491223180) (lf 6420241643651337650206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1053954476615417994) (lf 792718755695558664) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905641205941) (lf 107762206408726) (lf 136905641205941) (lf 136905641205941)) (lf 819749701120606252))))) (node (node (node (node (node (lf 1204357) (lf 13087637548) (lf 1204357) (lf 1204357)) (node (lf 26941189349415) (lf 94568603549726) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 10402988040) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298276040563618513108) (lf 135249997512726) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11476787339) (lf 13690830883) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025317) (lf 98967589650476) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917328870719638) (lf 11812429872) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8120967233) (lf 8707746005082144538672) (lf 8120967233) (lf 8120967233))) (node (node (lf 10256632915856606773254) (lf 810742494416699408) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548467) (lf 123156980039726) (lf 1548467) (lf 1548467)) (node (lf 876579) (lf 7674593206973476683784) (lf 876579) (lf 876579)) (lf 3506491)) (node (node (lf 1026915284114751620) (lf 7084261378811794538524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728707) (lf 109964048269376) (lf 1728707) (lf 1728707)) (node (lf 16980484331) (lf 101164465455116) (lf 16980484331) (lf 16980484331)) (lf 107213926793232))) (node (node (node (lf 4630585349) (lf 1008901984982138926) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 8264952079822667284510) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 1071941932861472780) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905775440055) (lf 7305739405685070168100) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 774704907278172292) (lf 15033720928) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104730989123407855654) (lf 9298023798844391161900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 1071964473856475204) (lf 1810587) (lf 1810587)) (node (lf 3211535) (lf 127555697705016) (lf 3211535) (lf 3211535))) (node (node (lf 1515671) (lf 1008901980485435408) (lf 1515671) (lf 1515671)) (node (lf 4094074909) (lf 7527136372163099492404) (lf 4094074909) (lf 4094074909)) (node (lf 7047258181) (lf 8707691939896383438856) (lf 7047258181) (lf 7047258181)) (lf 3342663)) (node (node (lf 3825606695) (lf 95667980976156) (lf 3825606695) (lf 3825606695)) (node (lf 8412670170696942895236) (lf 9298167925027583557696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958123) (lf 6493992582353198022670) (lf 1958123) (lf 1958123)) (lf 123158389325840))) (node (node (node (lf 1006706695) (lf 1116991671687995444) (lf 1006706695) (lf 1006706695)) (node (lf 3288702993) (lf 9298023791147809767454) (lf 3288702993) (lf 3288702993)) (node (lf 5839167571) (lf 1044920335634071572) (lf 5839167571) (lf 5839167571)) (node (lf 66528306077753) (lf 6789194543922755797030) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 95668115988614) (lf 1135024762163740739) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076653869361651826838) (lf 9150593961442522431532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 1071984265065775208) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 114362497499206) (lf 3359007) (lf 3359007))) (node (node (lf 10537312397) (lf 1008906378532012048) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 6493893502061884063756) (lf 7449927751) (lf 7449927751)) (lf 3539291)) (node (node (lf 10920724719606016802824) (lf 8264961085922410414108) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 40136939708425) (lf 136353133035596) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638077617) (lf 7674674275065304383502) (lf 15638077617) (lf 15638077617)) (lf 918820090991370268))) (node (node (node (lf 11208417415) (lf 12886237248) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 8265105202209998159902) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 1071946881670430756) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104597410012) (lf 8560181054193896308774) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 10035389090457605734408) (lf 1008892084880637968) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 136902151184567) (lf 7896071250339426730030) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376054815) (lf 78074452492296) (lf 6376054815) (lf 6376054815)) (node (lf 3506477) (lf 135256305746036) (lf 3506477) (lf 3506477))) (node (node (lf 1843393) (lf 954875276826345488) (lf 1843393) (lf 1843393)) (node (lf 1564831) (lf 8265042165009354391606) (lf 1564831) (lf 1564831)) (node (lf 15638257865) (lf 90169349013516) (lf 15638257865) (lf 15638257865)) (lf 3252619)) (node (node (lf 90673421184014633310388236) (lf 117658213859356) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455598217) (lf 138553498501216) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528305913909) (lf 101165002326036) (lf 66528305913909) (lf 66528305913909)) (lf 864777994370547742)))) (node (node (node (node (lf 1204359) (lf 1116987276527599660) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 7084333437505344225310) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 698136016963354636) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298262528114529304756) (lf 7305658340891777351716) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 24740957888523) (lf 954875276826345539) (lf 24740957888523) (lf 24740957888523)) (node (lf 9002857885867424759956) (lf 9297969755648862617644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 882806692436803640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 9002947953457562779696) (lf 3326211) (lf 3326211))) (node (node (lf 10671546503) (lf 918828887084204048) (lf 10671546503) (lf 10671546503)) (node (lf 1564843) (lf 8265105211006091182126) (lf 1564843) (lf 1564843)) (node (lf 1876163) (lf 9002758780282980319240) (lf 1876163) (lf 1876163)) (lf 3440961)) (node (node (lf 3691372583) (lf 9150296715071022415900) (lf 3691372583) (lf 3691372583)) (node (lf 97926681079912863791333380) (lf 8265060184905422045248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980484325) (lf 8560172032700990390284) (lf 16980484325) (lf 16980484325)) (lf 100066497314832))) (node (node (node (lf 4630683653) (lf 1116988373153112110) (lf 4630683653) (lf 4630683653)) (node (lf 8781442908838841073806) (lf 7527091324072197799966) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 747675611723776014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 135805995245751) (lf 9002839860469435924516) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7527046286980775231620) (lf 16643981379) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802505339063) (lf 7822338316140471222316) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728715) (lf 1044943975603830854) (lf 1728715) (lf 1728715)) (node (lf 3408145) (lf 135252279214136) (lf 3408145) (lf 3408145))) (node (node (lf 101165137297544) (lf 864790088797028368) (lf 101165137297544) (lf 101165137297544)) (node (lf 8389107741) (lf 9150449850652492824628) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 114358336749576) (lf 15906709733) (lf 15906709733)) (lf 3178833)) (node (node (lf 7046897703) (lf 9150368772665060474908) (lf 7046897703) (lf 7046897703)) (node (lf 98531217821732469624815622) (lf 9150503904843137646664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958063) (lf 6494001589552452780046) (lf 1958063) (lf 1958063)) (lf 138546787147792))) (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (node (lf 11879702701) (lf 8265042151815214858270) (lf 11879702701) (lf 11879702701)) (node (lf 16309215443) (lf 891797948437413910) (lf 16309215443) (lf 16309215443)) (node (lf 136905775456441) (lf 8560081975002093977638) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 44531361898509) (lf 1135030259721961539) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524279136309) (lf 98967723868206) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305037) (lf 5460866824533992112136) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 130855172161606) (lf 3490079) (lf 3490079))) (node (node (lf 10551816850382935736334) (lf 918839882200645648) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 8265105214304626065460) (lf 4228309039) (lf 4228309039)) (node (lf 16577798375) (lf 8559928838321111941132) (lf 16577798375) (lf 16577798375)) (lf 3473761)) (node (node (lf 11611234443) (lf 7822284264148849655836) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 9298113888429124780108) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857454665904) (lf 108861181181966) (lf 130857454665904) (lf 130857454665904)) (lf 1008895937198424092))) (node (node (node (lf 1122313) (lf 954868679756505152) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 9298275992726942973982) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 882796796832153638) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1139544861982818492) (lf 129753513033766) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1220629) (lf 783713199668314128) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 7527172397661583638574) (lf 16711622837) (lf 16711622837)) (node (lf 14967038111) (lf 81372987424776) (lf 14967038111) (lf 14967038111)) (lf 3506479)) (node (node (lf 1351843) (lf 14227767312) (lf 1351843) (lf 1351843)) (node (lf 12953575601) (lf 9150503894947532996662) (lf 12953575601) (lf 12953575601)) (node (lf 1117020816129425608) (lf 6789149493632830849036) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3219847)) (node (node (lf 95119232770189) (lf 8265096193911231774748) (lf 95119232770189) (lf 95119232770189)) (node (lf 936859236700815496) (lf 9298167936022699835476) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905641320629) (lf 8707908119275567382548) (lf 136905641320629) (lf 136905641320629)) (lf 13087522846)))) (node (node (node (node (lf 1335435) (lf 819750800632234030) (lf 1335435) (lf 1335435)) (node (lf 91277957880799342247591950) (lf 7895990176750040891422) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130305886871749) (lf 792718755963994124) (lf 130305886871749) (lf 130305886871749)) (node (lf 113038991888536552793096246) (lf 9002758795676143108132) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 42334217805837) (lf 1117004865827602499) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 8264961094718503436332) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 12349300792) (lf 1007709) (lf 1007709)) (node (lf 3514795) (lf 134152230699056) (lf 3514795) (lf 3514795))) (node (node (lf 14429905047) (lf 1116987273641295888) (lf 14429905047) (lf 14429905047)) (node (lf 1400987) (lf 9298167915131978907694) (lf 1400987) (lf 1400987)) (node (lf 1892547) (lf 96766150443016) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 1035927981531652258) (lf 7527046286976412385308) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713432342661) (lf 117660629778496) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980484269) (lf 127552744914956) (lf 16980484269) (lf 16980484269)) (lf 112161125400592))) (node (node (node (lf 11074084997) (lf 864790095440904244) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 9150404802561591132190) (lf 1450033) (lf 1450033)) (node (lf 53331750395921) (lf 936833944174329870) (lf 53331750395921) (lf 53331750395921)) (node (lf 9150697582724241866934) (lf 114360215797796) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 25840603766799) (lf 16913031292) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968418983) (lf 117659287601196) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 1044949473161969744) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 114362363281476) (lf 3277079) (lf 3277079))) (node (node (lf 1302683) (lf 1008905279020367888) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 7822320306140008218676) (lf 16980123837) (lf 16980123837)) (node (lf 16443613413) (lf 129751499767816) (lf 16443613413) (lf 16443613413)) (lf 3539285)) (node (node (lf 7046832165) (lf 7822230220953321111580) (lf 7046832165) (lf 7046832165)) (node (lf 1035945575462789314) (lf 136352864600136) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960209) (lf 8707610878401625505806) (lf 16040960209) (lf 16040960209)) (lf 878296495806578716))) (node (node (node (lf 4765048839) (lf 1008906378532118582) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 9150503881753393463326) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 747687708499165220) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905708437688) (lf 7674674288259443916838) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 26939175837705) (lf 711654505045000208) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362543157) (lf 7896026214343152943150) (lf 4362543157) (lf 4362543157)) (node (lf 16980353237) (lf 7674476113383164837896) (lf 16980353237) (lf 16980353237)) (node (lf 3227943) (lf 130855843250256) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140077751713934) (lf 1116998268757737488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 9298276004821570879540) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 7674512144379207122956) (lf 16040911047) (lf 16040911047)) (lf 3178857)) (node (node (lf 8633859947400709554314) (lf 7527172387765978988572) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101532530700077006856) (lf 9298276018015710412876) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16443662515) (lf 130851414065166) (lf 16443662515) (lf 16443662515)) (lf 1134996726765027356))) (node (node (node (lf 13490004103) (lf 1135012667535679552) (lf 13490004103) (lf 13490004103)) (node (lf 93089501971846011145191444) (lf 7527055302971760164908) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 1044926383417786406) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510730462) (lf 9003056034351061729318) (lf 16510730462) (lf 16510730462))) (node (node (lf 10537312389) (lf 900806791724777488) (lf 10537312389) (lf 10537312389)) (node (lf 499755) (lf 9298059828740921819182) (lf 499755) (lf 499755)) (node (lf 15101321425) (lf 6789140484234552836104) (lf 15101321425) (lf 15101321425)) (lf 3359031)) (node (node (lf 1351717) (lf 16912449552) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 136351656640566) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906726091) (lf 6789194529629104635916) (lf 15906726091) (lf 15906726091)) (lf 3473789)) (node (node (lf 130303739076749) (lf 9150548916650155622428) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 698136016694919176) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104933028053) (lf 91269531746326) (lf 139104933028053) (lf 139104933028053)) (lf 783720904101576748)))) (node (node (node (node (lf 7158066364012550996100) (lf 918841538044854318) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524477583) (lf 7084360459103108497438) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 936833944040112140) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 96768029491236) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552835723) (lf 14228414548) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508503) (lf 7822284272944942678060) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608356753915930) (lf 13153894427) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227913) (lf 107764488110136) (lf 3227913) (lf 3227913))) (node (node (lf 7896026205551422750854) (lf 900815587817930768) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 8264961099116549947444) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 7231952413996934955016) (lf 1925283) (lf 1925283)) (lf 3211591)) (node (node (lf 3288653861) (lf 9150359765465805717532) (lf 3288653861) (lf 3288653861)) (node (lf 125907840311429) (lf 8265096213702441074752) (lf 125907840311429) (lf 125907840311429)) (node (lf 139104127393965) (lf 9003056020057410568204) (lf 139104127393965) (lf 139104127393965)) (lf 1597456))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (node (lf 4362477615) (lf 105563719991326) (lf 4362477615) (lf 4362477615)) (node (lf 14027432137) (lf 1071941932995690510) (lf 14027432137) (lf 14027432137)) (node (lf 8121147497) (lf 134151425392676) (lf 8121147497) (lf 8121147497))) (node (node (lf 783713206178758790) (lf 1135023665269669972) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7010591510958326464662) (lf 8265096202707324796972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 15570526312) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 130855037943876) (lf 3440925) (lf 3440925))) (node (node (lf 10478020865789331144716) (lf 900819985864507408) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12684992669) (lf 7896125296833490157620) (lf 12684992669) (lf 12684992669)) (node (lf 16443547813) (lf 8707908112678497615880) (lf 16443547813) (lf 16443547813)) (lf 3539287)) (node (node (lf 3825606665) (lf 9297969746852769595420) (lf 3825606665) (lf 3825606665)) (node (lf 1035945575395639430) (lf 9298167929425630068808) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040730801) (lf 7674638246268285353998) (lf 16040730801) (lf 16040730801)) (lf 819744752848519196))) (node (node (node (lf 13355786375) (lf 1135007172595253302) (lf 13355786375) (lf 13355786375)) (node (lf 16308936883) (lf 123155906297886) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 891802896575283236) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072701) (lf 9002839861568947552294) (lf 2072701) (lf 2072701))) (node (node (lf 10035244958226898321416) (lf 900805692213133328) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 106115288719541) (lf 7379562416274619760686) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353181) (lf 6124958618387998687240) (lf 16980353181) (lf 16980353181)) (node (lf 3375405) (lf 134155988795496) (lf 3375405) (lf 3375405))) (node (node (lf 1581215) (lf 954873077803057168) (lf 1581215) (lf 1581215)) (node (lf 12819292319) (lf 7822284278442500816950) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 6125057699778824273932) (lf 15503777959) (lf 15503777959)) (lf 3244399)) (node (node (lf 59926672416781) (lf 7896125283639350624284) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 123159664394326) (lf 128107132035271) (lf 128107132035271)) (node (lf 1108019665060905138) (lf 6494001592850987663380) (lf 1108019665060905138) (lf 1108019665060905138)) (lf 783715955963707422))) (node (node (node (lf 1006739467) (lf 13423108168) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 8264925065921484406828) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164807) (lf 828759098861748272) (lf 135804116164807) (lf 135804116164807)) (node (lf 135255903944894) (lf 8560118009296671146032) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 14295670933) (lf 1008893184392282128) (lf 14295670933) (lf 14295670933)) (node (lf 1007679) (lf 9150503890549486485550) (lf 1007679) (lf 1007679)) (node (lf 876645) (lf 9002749773083725561864) (lf 876645) (lf 876645)) (lf 3359035)) (node (node (lf 125906229502117) (lf 1135030259721961488) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 9150548930943806783542) (lf 680003) (lf 680003)) (node (lf 1071986469458493610) (lf 9002803818478277361676) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 89620666875920)) (node (node (lf 8707709976289488486540) (lf 6641602572536254922782) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 828747552714588168) (lf 1679437) (lf 1679437)) (node (lf 136905641074869) (lf 108861718052886) (lf 136905641074869) (lf 136905641074869)) (lf 864785697394393132))))))
set_option maxRecDepth 524288 in
private def p27339 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c14a418b82de062a7c8c0571f213ee62758fb89efb04dc7be4f5f870a3d7a345c3810d153d1e1c08f469eb70e047ad4f5980ce3d62112c063044903b609c80ec83af05cc0eb419982e206620cbc171032d0ff61c283fc829704d40a5418982de06220c2c16f0309061e0b78186832b05c40ca43a387020e8a1d4c38107510ef61c183bc84cb05d41324453870e114a0c1c16f0305055e09b8156874b0e041d243a187020e8215ec06705793f3e0338fce9fcf018c7f34f7786c23dda792c06b1e493d161c08f449e17136c785500980a2015c6d25007883e0e92802c313061e0b02801c4490909400627f85a484070a5c7f841fd83fa0c241014fff87ba3cfa05cc0b9020d3ff602f8f3e9ff7017c7f0c5571e7d140e29c85029e030d7478046db8e121b6a7eac3fb08593ec62768f5c9e6b15542ba8524857b05c415e8f349e3b05c4159855d032d1aae0b886aa8ec705340b4475f8d7a0db2232c4651f610e461bc83908daf0cf418c419d80ce05c415e819c856305c41588f1c8d5715747ea448180d63c9a1d8c4811fc102f6104854b02da0dec7fd875f0ec61d9c38487210dae1aac1d88191020a02f27fdc5730b493fe601c807a9fef1d9c3af46ff8efa1bfc1814ff586720a4a7f9c33d05150eee1c1855107c60eea7f8c1711e3911ce31482c488df11bc25184729fdf18a424543a787020e9a7f6c3ad1fd702ec35487209fd3096c198828a9fc73eb41ae831304551db629281d50b5208c23b4c03300f51ad61f48fd88c2f1db435a4503870200fc7f145018a06140427e84770a920a7c39287690c2d3f4e0b88fd29fcf087c7a94fe58a2e146400f4fe3884a0e927f0c47f09693f7e2a383ac9fbb186429242bb8bae0c6215bc2b705760c623b4c7490ed1066e0b8819a8d3b1a7403a4fdb8aa20f6c7ecc5330add3f5e38c80749fab0acc0cd4fd385d2066a7e8c6b30d913e2e0ea83188e333e2c38c4fcf8aa63d620fac043025d07b60fa81ed06313f3678f871e891b12ac213448b891612a42464f3780d63cda7e5c44909113f262e9853d0a493f1e7e38108818f0e040634fc78d6e1c8a2a4c54908ee0eba163c55b00be0ef2162c2c5061a0b1a7e2c5310ca215ba354c7670d511d862e9864d0c6d0ede1c183b68d6f1d8435b429580ca0eea148c295060e0a4278ec06b1e393f0e08984ef09113f0607d84d908d93efe2508fbd86c219ea7ddc6231ead18460b7803d0305182e308850d0c153ee6182867c9f6f1ddc372c7650dc93ed62f285e717453ece0e58218831715040c54fb188c212d2040c081014d3ebe2e98608855f174c29e8608855b0abc15683189f5b0d7415f4fab8a46007a7d4c6491ba53e9e04080be9f4b0204055419d8aba0672208c35708213e8e06181cf010208027d0c381099a133c1d446f98ed61be27cfc1fb0406073c0544f9d810202a27cdc13b026a02a27ccc44b0bbd3e5e04080c09f2b05cc0e7801e9f2700442924f918a960eb61bd83ac9f1f05c42ac85249f1b08244914f8b8ede1a7238ec71d0eda1a6a7a8c00f1ea13e260e6822a8e6b1dac39a438f86f20e3a7c3c76d0e393e1625384b308513e0e1bc8527079e0e3a7c0c5d509693dfe302866a9efb044c2778156816313c41b3867c815b02b400280b09ef710dc0714f7989aa0e4c2144f7789da18d433d4f758cf20acc1194f738ada10fc2e84f718c0217c42924f6f86b613ac33d8555066e134433685751ec912562758f6c882307341268230881f103c24a84109edb0d6c33e4f6b88fa3da634986ca9ecf136c3364f658cd619b42e985370a493d8e12885ca9ec305bc01b853f050e0622345c04307451a26000868b0d113d7e2bd83fc877f01a41df44838c3219ec25485de877f0e0c241855b077d3d761b2867e9eb714cc1d04f5982e20ac40cd4f5786c219e2231c45f08c612d27aac4f302d13d4e0b88553033108960438225017d3d4600a80c09e9f3bac4f18095133d3d361c0816f008a007a7a5c44909693d261ed86d29e8f14e421183a88ebb1db43ae4c3f987e12d27a2c541008a0e927a1c5d30c6d3d061ef86d38aa23cfa348c6910da5022e09d808a87730e0c1dc4f3f87060eea79bc3831e6d3cf61288f3186ae0dda363cf310d8d3cee276867c9e7306742ac855d0cfd3cde2af83ba9e6b15740cd4f3382e20672798c77d0e953cbe0e682309e5b13542354f2b87060efa794c15f14bd3c9e1c1855f077d3c960b8855f03391a9638d87670d493c8e2e986069e43134419e866c9e3f1dbc38c4f1d8abe066a78dc74b0e731df439c473d8d661d32370c7730dc11a4e349873c9e330ccc7874f178de61dac35f4f15826e04ec06047758de61dac3ba4f13839a08b2788c17302ea0c62787c1cd03fd3c36184822c9e170d042cf866e9e13016403d800501811c561a487148d2b1a5435880e28d7b1c34359c7730d791a5e34b86b28de31dcc3784f07870a0e1c25a4f05865a132c7784f03888e11f2780c25b1dff073419c83189dfb04c426581408e2b096415440c78a7a0e9a062c0c5001a031a34cc6990e291bb63b286ec8dd31df43744efb889211b23b8c7730ee13be602c80c09def1c2c77ac77d0d8d1b3e3a986ce9de7139453046c38d2e1b0a778c1310122050c777c0e31ddb1af43b986ae9dd73bac55a8093122d3bae048809712d5) (ReplayFast.packedGroup 6 0x11b4234905780863ce282ac0410305414e29a8184a0a306140c1850900060662827c06907713dee04a80b7047a054c7bd904d8d621b32825c535006e061a7fcc3e31ff11b5e306860704b61b5a075c0eb04c9117e031845ea0930d9c278867aa08f13ac33d504580ca3f821c8c4570721088603182209f9b00f40c34f919f9a3e42817c541205d40ae020902aa087000c0c450418a82011471e503f83323c040cd503d808214fc1448188a0771cec23c5039807e0e8a81bc541008a0ea281ac0851ebd40ce28d850b0c1940c61438188a05f01141d343e58a660f943a250178086405a3a2c03f0e8940b608484751e5540ae29a9029850a0622813c0690da514b6296838e87bf15441ef502587f215fa810c25b0585407e32882f287bf0f7c14a4ff78abe06627f5c547009a008c06c8fe98e3a0eb27efc0471fbe1c7638e80749f0f14fc0c44f4384b60d741614f2989421222793c3391e1d3bc608680ec9c8314d40c34e3f8aa614d471ec19b0332062478081869b5715040c4476b861e07fa3abc541030d1d260f881868777017c1dd467586ea0952283c037030513fe02f83e300f510c601c83e900f510ae21584a50861117e11385591e650886113876a820f19d46f9404f9b56013c27f805d0aa6066c14b8199040a117c1f48e37025204943ab80d51e52041c2d18220820f0f040288e3106f638f46ee8df31fbe00bc074871f0e421c8c7fb86b70e92041c2838f428eaf04b4094845f009e13fc02e8553033615b44ba8e2905b60b7449a8fe912a113fe09684fe8e0300ac20384fc8c831b9438045a58e0a1d3227ec43b0e621cbc78f8f8709f915c60288fdf041a3faa27fce3909fe3bc4714450184b60a2a27fc04f00ba3c9c1d5823702e2117c1e083ed024a38e471482211be615147ef87211f0e3fdc3ab84ff0c82191c7208e3f0aba06643a182050ae2169227fc5450ac613fc28085a51c82081480cc55d0331405605b8b04a01b098c7cc4fe383aa1492793c04f00ba3c9c71942219c3e088471e4fc988ce0ea27c1c57d1edf020c0eb46a58a5201fc01581df01321a941c74f43816a1a2238dc54f1e851b6e7c180b98e3610ea027cdab1c22117c80c83c11ede3f247c887270db61c8c35b854b06f6013c0b6812d024a04a47148df31bba0a6c01780e9032202e43474fc988be0fa47184f6f88be4064794c3e31c6538d61b083189c4f13443334e1d899a11aa6f8c4cf084d14ae0158f6e872314ac1c8493f80721df629983a48ecf153c327856e88bf36ac7e48033025a407480a812508be403c3b38fc9025a00cc80e877d00a224fc7148e1105363e442a587270db6064410885bd1c7924fe0928df28efb38dc6f88e271c1e0a6c3be85bd1c6a08445b28af106ba407a3bece271be2383c14d8e1d01aa082449f8fe3123d1d9e80c805d0ed23f2233ac4771c81117e71b87671b563f242818033024a38dc094812d201e1df47148533074e0e9426a8419203a19d421c80d51c3e117c148846d095213ec5a3900d05ae02dc7948b98a01b2d1c58382d704a22e6222fce37201e1df40928fc90a0600cc29983a7074a135420c901d0cea10e422f900d204213ac2788a5ea04338dc8078fc900661df429983a5074e135420c845f201a0494281812d203a19d421c8df3016e13ac8105023960a041456a502197be2c1c08285af06ca2dd480fd01f046937d625484fa8ceb38dc0968e29025219d414889351bba09cc71f467588be40343cd877d0cea16f480a46758efa37d42a787430c96174c33a857f0c6e407e18982be8edf1dbc7158e0d035638627e4cfc91b55406e23584af08513f2671b8fc90ece406a38dc7330e35406609690188ecf1d9c02f87651c620f3c71c4fc99b563f2480d8e36a03b017403d501b9ace033c4ae50199c5238e40d78e10a02f119c063500f80be0ee27e4cfc91b553fe602f87649f933fe402e8fc9024a38dc6b380cf025204b48078df50a9e192c35a4df59c520b147088df5128540567148e1f034e3842809c4f102ad404627584faa01f38a41488d671bba38fc06782731269403663084b49f9338dc7e4805f0ef90fee1fd808aa00f317c25a4fc99c6e0ee43be4df585360a746fa44fd871e13f41d64f7581aa033c6b04f6f880e3e0a79cc53907493bc60e08e1e8efb38cc1e48e388ee712a4236476f8ede38840d38e128edf06bc0e08e0a844308843b5c55903311d9e71983c31c610ef62af83bc8ecb15441de40bd809e02f23a9c3611ee91d461958ef08e93151c2d2450180aa14023a3c1711e711d161c090068e870e047e4454986f6152238bcf6f092905060988140829f04cc0a741538266054a331c65d0cc505ee0b5817a828704c40a141458262051209fc131027d0e361bc838c8e2b0b2c38a4151826605420c8c16d03210ebe1bd83ae8da31c5c36846c58e2e1b12396c7530ea11c263a9872c8d1f1c2434746a18e121a82392c7490e491ae63a486b88e571d9439547298eca1ca236ec7650db91ac63b286b08de71dac37947058ee61c12346c7730d191c1e3be87068def1df437b47338ece1cca351c76f0d45127e3a3849e8e831d1424f47078e82127a382c743093d0c0e38383028e071c0c18147018e0a0c0a346c7010605000634680008d1f1a3c000500b8aae0eda7efc0511fbd0b1e1c182c6852b)) (q (ReplayFast.packedGroup 6 0x8c6094cab99420f1c6554fe59fca0f4c1ea8c9c9fcb30141e78c009f570f4c6504cb38a361682647c0dd01ae307a645cc870386301a642c23b121915c603f80cd0ae13206144810098fb0e041c183f298f714e420e471d837a31622a4c71d0a913106026804b0092320c63482b1189929de09c813b0a423eaa20ec41d074926562fb866a921f04e409d8fe49007144c2d047878b8210b6643842d19811db606d8407121d1a96486899501262aa2216c78706160c5c0ff8803085a1db425884a7007200d423584b3085e00dc61081df0d4a102c5578c45026a265c185831501e62a14096828a8d4b00e40ef8c250d4a06dc2dd8ca4813301fc06680988edb10b460346a5a1d6327406d890e885b10b44018f150386308c2a68c230f0e0024005830b062e07fc18881a9036a06fc60a8c1318f6066429a851b0ed910b6401878706160c5c0ff8c41085a29dc35281c31e2a30f2352c1c30d4a32940228bfd836a318a352c0d7078e1a9253bca77038632ba53bc0d70966129c2ab8f3f07820f642178bfd1e2a077c53b8c3497fb035c3528bfc885b31042168409038632da620c1b5188110b606b81df06160c5c0ff84b3094e10b44874c6599560f2c6594c4198ca01bc87381df0f0e0c2c18b81ff096604e425384b102763d340208535085e06fc64090e308e206a46378c4118fa102c22b8aae990306a46364c65837e200c2a680d703be1e1c185831703fe066464085a918c91a9620586a4990316ec185831703fe12cc253842d1c6e10244874c6584421534005813906160c5409d8f4d008214d48298f8f18ca30cc647828f081617bc35283c10add319618a84b10d56319263dc3150962304c6118c190a6a154c355852518cb438c2ef4c3f818208c2612cc25008a00e45fc4c25980200dc62e4a778816243a401c3170622200c78a8230900730944018a7717f2439c0e181990aa6318a53bc803184a439c0da81b70332154c6054803984a200c60981b7033e308c7a98c149007129c2598787007210bc185831703fe3094401803914ee30fc62e4a77807206dc0cf8a77081632947a98c6e94ef29dc120890e984b129c259813b02723d342178787006e0c2c18b81ff184a2fd40d48c150332154c0e18c22984b077c6128c3f88162ab2612cc01035231bc0cc855317fb070c65247878f0e207e25683110cf9200e40190e51849200e0ed81df18c91f263e4820d041231ea3e4c4b3095a129c2588c2d041630fa3c3c30b062e07fc2598139094e04ec3c38c8b182e1f2462c8803085a10bc1c0801f02e231a40d285bb1911200e62c81e1027204ec8768409081632146408381003e05c42888c69074a0f9c0d18bfc8f93305c645830b062e07fc2598139026a129c09d816f1e9a007c2178c810816200c3e480910f311ede09c813b21dd1e1e3db830b062e07fc3c38139027643a40ee81df182605bc00f81df027604e40ee8c131e9a129c259842f182a0c5c1888f150456303c87882090b06207a878cc15062e0c2c18884a70456303c104866d106543be0c3816f0a1e007a874c30b062e07fc87450ed827204ec4008803003d43ae8758409080a306a875cc1f08163272874c1390276201c402801ea1cf439c0cf81b517f5439e62b81a917f131e663c81b70356315a63ccc63033e31da3dbc30b062e07fc3c38139027631e43db801f02de439a3dbc30b062e07fc3c38c790f6e439e0cf8c648f6f143c0c34787896604e4253813b02e2007c1c0850f085e1e1c61287b7030e31923dbc13503b643a23c3c4a709660e0421790e703ba200c3c387b7036e308a3dbc4a709660e0421781dd10061e1c60d84050b76307a3c3c13503ba1edc04981dd0f0d439e287813521ce077c874c8030f6e024c3c350e7830e304a872c1dd18253dfe26b833d1efd438e1438184a1c3025c0a150df8b12164429250dd8a7214dc23450db8686137c864866d0bd64352387c6f90e1d43662bd84b4872f05cc0b8822a823b10fc1cb83f68233046408e801ea1af112423550d58b1e161c29250d38be6180c29250d18a2a142430650cf87ee0fbc2a88f2a85ef12fc86641eb895e12ac24441e783d60bdc0f350cd865602440a150cb8aee0ff2864c3430cd5425626f9094a1830c7c11d90c0a18f33f472181b11c29431628d860ea1870d94119c62109da19ea117c233061e08ba860c1cb03d142fe2d790baa15b18d485650bd81f611aa85dc3650cf942e6268866ca16f15740cb50b58bd209ea859c45101d942c619b866ca15f128c24450ad822e0b0a855c6f304f142a62768f6ca14f14ec0c341e58dfe1b7c0f250a58bf20a32851c53b03094286311867aa13f1b3c377509d831e084a3bac77504f1426e1808278a1331ba410c50978b06131c3315095868619b2849c5af1f7542462fc866aa11f164c2c58524a1070d04841508d8bee4222845c4ab085942261a084d10cd5421e07f846ca10b1be4365508389a241b2840c53d074941fe2ac8196a0fb16bc1b2822d20f7018c11850798346393a83bc6c50e6d41d60fc90738a760622838c0f9051d41be2248486854f063c1534b378bc6179459b506d8b2e19b2835c55b076d41a618981faa0cf11242345065861e07ea831c73508b1418612c86fea0bf103439586c08ef3156c7fe47098e121de282ec53f0309416e1fe84b4a0b3) (ReplayFast.packedGroup 6 0x4dc0b4438f8b6e0e3609a84ad094e04dc27d816885630ac463481c318ed0ac60d481b1191102e61758376811f18842424051990e014404780cd01a22fd2047c051190e00940478bf5181e018c0d48c14811f014464380d717ee321c06b8051004a018c06d8c0500a22fec643802500060c5c18590e70356302c72085c103fd0146643802500ba01640968051019a30cc0d38c2c80a330640d38c14805714e401c83e7083900960158025190e0704024c12d192d00ae01280490a8e00aa024c049190e05bc0b88c7880570144872802a80a301240128c87085a014478a8049198e321c18b8311046230f4106804918460094643831706160664487803703f2318c0ed8a7880a3331c652831702720c4425384b1027631dc116820b18f2069c29d80370312326400f8f61050a33242388c4708ae2092024c787005710b40478049005616d465b402b804a00ac0b88547009232740478559190e10b409c84ad094e12c409d819b00a214ec01b8189003e0e0c65481c1192a1aac7ac8f61050a0b8c65e8c51091e32ec621847108ee18f422b8bea80a3012464381b71c6d0126012802b02e2151c21d84fd00920f241e78c9a809313f421d802b011e15640cc8205190e0e3c06d85a3004a05c42a3818d0092326c1c6854500a201fc7f64049827604e401581710172007c643838f01b612cc25380250a8e10a402440b9990e10ec216802b004a05c42a3808f0b6a0e3c06d82b1080e02e429544fd805600940b8808f0ab204e409d8383003e01e479f42b1806e0ac221dc42d005612cc253802502e2151c214808f0b6a321c1c780db194a101c4b2438f811e10b41c785b518450e3e643802b011e088460780d5004a05c409c813b071e00dc3cf801e871f06dc609408f811e173a158cca5036e3172101c0370f6d023e0158317062204ec09b8553187e0662015cf15011e321c2168203190e0e3c188831704560ac4185808f03f2009409a802b0a321fdc3dc81db012e317c40e8fff1f0900ae0158c87071e036c188831704560ac4185808f03f200942a384fd078210ec48281db18ba0f3c631443b896612b425384b10da610ea2a3c13902760e0401c801e89fb321c1c7831705620c2c04781f9004a12cc25684a7096210a463c84fd07c610ee21d8c7089fb31e425984ad094e12c436990ed0877067c803438f811e321c60a819f18250ac60158c87062e0c4478a822b0562305460780d51f190ac618883171e2a08ac25982b10616023c0fc802b004a321c21684a7071e13f4214843b0a8e076c3b6454781b6315c8048c2b0a9601fc1048fec89fb0c4418b822b01b604e409d8039003e080c3c4438f827204ec1e1843b0072007c1c785b50f92208221dcc5d186a31bc0ed820914f10fc64ad88df012e24321c7c3c9197d0ac678a8317011e10b464383110456208c101c7c90b6a31e2047c02b004a321c21684b3062e04e418884a7027605bc7a680370852007c0478f150456080c06d88230f9216d41588c77185a31bc1e480510e010ac610481ab1879080e60a8c0f0412208a047c383190e307464d80db0093101c3cc402b983e321c01580cd1e2a30da015cf1518e6307c0128c87062e04e41858311027608ac61b82090f161e2400f803703f238dc0ed8904804b321c18b831121d200ac6028c8f07e232e4012822d18e6082c4914025a1d200ac6028203195200946438c8f1916023c0268139027606d40df8e37192a3d347e786ab193a314465e83c70a9100ae024802b004b04e409d80251e9a009a015c049040600ac60e83cb190e43a4647842d1916023c1588547184d0ac60268fe88057321c64590e90406023c0158407071e012464d83cb085a16d4158438f8092321c09d81391e9a06d463040498056321c18b8139061604ec5fa80db080e30047a681f917f2076c488402b885a321c64590e90406023c09c813b00922fd427e8bf91e9a30042da8c03078600ac06d813b026e30342a3857108762fdc398872f01923c7c3ae820520020e3a27ec04906160c5c0bb81f917ea321c0ed80db12210fc6643842d191643a410185b5011d0126874820318ca321c8748c8f040604e409d8049183a01340da8c131e9a009c27e8c1a871b329c61a822118dd0ac67f58ca68093321c8748c8f00921a7c399843a8093321c8748c8b0406023c158804d009601246388c4f1f9e06fc64842b1990e008c8748c8f00e9023e2598139026a129c09d8c23181632dc6578023191e0f2c1bd804d0562157c0ed8c6302de3d3421483f1194a275c43d887d011e007c0208c4701e31a7478f868901e20e322afcc23181632dc6578c8f056201341e58023096604e409a84a7027606d4631816f1e9a10a41f88ca513ae2aa443e801f008205f46238b3301e601d438c838c856304e409d840705623292101cc8b190e1d946058203027604e4158cf4d17f9080e6438c8b21d21d9465b8c0b191e04ec09c838321de05c400f80210abe32941e881b518c6010462382b118aa080c02480e900ea1a6c30b902c85630ac48754f498bd6177a3b2d0ef21d212b42588f4921e20ac43558489219e1d92878cc87180e06fc64b50ef980e321c0d48c74984f16d461350ed98e631bc62b840703b62aa2875c1bf193143a66458787197d009e011802718350e461c88c44a1cb16dc2164025804a))) (q (q (ReplayFast.packedGroup 6 0x8c2630c1d30469317e1b286330c5a316a62ec68313f1316e7888fe3063131661a683491469315e121824914fd313e1a58c4e987330e45a34c5580c61aaa628c063033530e661c8b98989f0d2456c4c4d808e1494625c019018531261b28f2e988f097c18c4c4587020e0c1f64c43820a053a620c9ef091e2f2a61fcb15016e29aa61ec50d0a1218da61cc2ef184930de18c8f1103a2149213fc33904fd309e6138b06986b2c545c0834b213930c60bf81fc984f02dc52f4c258d062f92611cef706d9308601f83a88bb317642924c1f87ee0fb402f8f2a983b01740ca44278726109a043c08703ad09fe0fd827f0631306e27883670cfd30663168524982f160c5fb4c1583a24092609c68316a530362738152980b13746024c0b867e02940ff4c05867e0294095814a98071c2c1b64c0183a215fa3a4c03d0e912ffe08284e702a12ff607f846e97f7132c86641938a4a2fe40c982c097f31874313852497ef02540f44bf584321ba43854beb828e0a2a599c56d0cb124fe07c833b0295243e0e681fa91bf16a42d68524910f0d4c7bd46a786ae1a9a43ec4e31e0521ee1b090ac907f112485e4825867641c23aec32b0eb91a8619e86a08d3b0cbc34e452d806214b240ec53f21c51f2619690968f6f14d40c443158a7a0c523abc0450ead1e6619b90b88f17137c864478787d224fa1dec06b0779062e022818a8edb0d6c7b68f350cf51d9684d81e28ebb1324870473389921d7c87045039e8a140c0fc473189d63ef2397c4cf088213ea390c31f04920db238ec4c52199123e264848e8e0316bc05846db9ed60542354c153209a0392353c2511e1a0dda351c4a1095217fc843435f82220d7c15f46a18bf219a234fc33920d20a3234ec4cb028515c631086568a0b136485e44fd8b3e3d9a259c0fb0295123e049814288470d942d786788843187c7ee441786ce13c4058867b0b563f721d6c36720250e461a4823b03960db4181829904250e3620b8423096905560aa836501890c560218fc8856315740cd428580ba1574820420384060a140e181b11b5d0a166e181a91b69080e66f8ce1035633a20f9ccdf033e337209ccda71b5e068c67040f19bb2190c6e940bb80063cfa04cc125091101d62cc80a8809b018c7cb404780263e4a011c3d918f50086660802101e21084158804d0192009403580f108420134064802502720ac40318067062e12b418884b100ea070c6578c55187a008c0238231198e123c665820d0e0101d60f98420809b013438e8c88809b070c5fe40238aea03c418a84b10562156409c8f5903e6070c0da8caf187a3154631837b009a034429d80c9004a308c0098003004601fc7c78189030e0a1414381d9188e177c0748f1d040a02ec35386a90d461a24390869f013214141c6807507fe32941e08f4483e703c409c85711906322462081bd0a8a31641d680c90e4e014460b86a1004601d209cc139038a070c63f4139a1d63222078c4ad062216d433e40c9807a04e2023c31706223c7483d86aa804333042e18cc1009200846038cbf036231d2010ccc1040614ec0f980f121c61a740228041004200f402480c9180e30e40238cbf194230846618fab01963f5c1c84203840610860248c06840732fc0de8c6081e30124078813b840604ec397420397fe080c60540f1809205dc34e81f3008200f402285c50842008406480f0884310846058bfb035e2ffa078c6db01e232540e28cb681e303c461e81c5186503c621684b3094e10a409a804709fa308c6528c4700fe101c1bc83d1110e03c44ed44fd885a12cc2538429026a071427e8c188db710b40108c05184a2fd42038c0b1fca1b6a2a3c73117f22fec0d08bfe884310842a347318e6206e40d68c568e6331b40d18c5a8e5f32640de8c5a8277071409d4547993206c46364421838a06b463b4203837607145fc413b981606e463141398a7607dc0c34049824a04a40248421025a12b42588c970a8e0fac1f184870e5e04ec09c805d02e2007c0968731190e00940d9820318c11cc6622830b062a1c64398828b04de20fa398c7191fce013a397cc75034e0684643871918c1151e0968421192e407403d805900be31d439884ad0962121c096831506220afc0d08547062e0c4409b87190b7a30ac11a872f18cd1cc662581a70342313438c8c488a8f321c0d38c748843000c01985c3004901260968049197e325c01b81bb18c1012665f812d009210842a38c69035e31fa2a3c1c1035631b2210c139027605c402e8547003e00941c1842107da01ea024c71918c206ec024442188423e6a397c21120462852101c1f704051c6601b869c8e0311dc582469d83e6429a34dc53f2061119e2338c808c7b1ee404887f68c2f241c04b8932871f0c5c1858135027602a4056803d03f50e361e383ac844700cc054421f84460312064c21f027604dc03180c8804f009c2e2838c804f04dc013831706220e3c0128063045a03122b8cc89079a320a013c38d0b8a0094001838f00a2170409a813702d2110c220812d1e72301c0138cbf062e0c441188571038630c22b8c5710abe0ac22b8ccab0ae2070c64645719fbe070c641455f80d63fda2a4c70d06d914ae372871089fb238c488809712c910ee77588e8885b10b421d80cb019e301221dcbf501a6307a216cbf7181e036461b441d826a) (ReplayFast.packedGroup 6 0x1c040b44c6d894612bc2174c6983c605dc1484c67824a0eb40b446a3821e1a8c62ec24f039a0d942d78c7908452fae250908a96cf0b142af8fee90b30ce40bf85fd05190a860998ef50dd20a8437f474789ba1d1a339c05900f507de65489ac814b0294634410f83ee168c087867310b2096c1b085a702d204d419d80f9104a0c64788828b1f06075c29f814b003230647df485986c2096c0888159075a0b0c05986230d0631b2339cb0703ee043c3398c25018a309c62b8b7510b219642de8dc090b3309c3108cbb1dfd19ce627810f18ae07dc2d1815916ea2c1c191865d16ce2ae44f486bb0d66072c09886e90dfe1c3410a829906d9043e32f8339021e096c339836104b60ce40b4813501f2329c18c862317d620ae7df814a821f0ce40fb85ab0b4e043c0b4813501f22164413882b18ce3bdc292825f189b17bc1474859818a309c19c85ab0b4e309477b8c4d061a0a2c147816f0bde41fc292885918e6063c6d84c4d86723c4463d88ab0a49043e0fb810f189a2c1a087c367067204dc78881f709e216ac2d380b31156055c7be8c6f021e042c62e825f1b863bdc2924c5d86720c64145817d1f2931361218367026e056462785ab0b4e168c1918c5d1efa31341b690490c4232f2626c3391e221c2c38686e90d6608640e4831904be3134657808d0d3a27a262ec24306ce0ce409b8f1102b2313c2d585a70b460c8c781870b06da412462e8c7b18e63c3262ecc5d0c6d3c0e1218367067204dc78884f1189e16ac2d385a30dd208640e4831904be370c33d86131e063c3629285fd0ad2196a781cc8b10b13bde0bf85fd0521370e12f85ab0c6e41220fbc1f71f76309265dcdc30e1507de0588c2703ee2dd40588c4f19763c0c33b84e11dee2c1a34ac6950d993bde191865d1e1a1b3436786ed14be04cc77b4f0d82a6297a781ccbb0162313c3858ef51e0628640a984e10ced3c0e3858ef50cee297c2768cca997702c465d8c25160e188477fc3230cba297c0998ccb0d9a1b3c3768ef787222ae26e1cef51996297a65dc0b1189e1c2c77a8c250c4232ec50c8c43161d32ee61286210e16184c0588c57189e32ea665cc0d17bd2d9e55c8bfb13d107de5b3865f04ce075405886790cee0c342508169067203e40a5828b014a07dc0f884450b992d9e1258b6698cf1a0c58a4b678162309c5b34c659dee05425b3cc250c42184c32f826703aa02c4627832318ca03e46338339189e32ec356870b19962d9c51a8b7d00e6139c35480df086a02346348b6c99970c8c64a4cbb9dea322c51a8c0d16f9322e37b86e9031e0b4465d4c6795b228645878c8b020a319c1b64ca9931a30344fa4c9188923f0262fc35302a50aae1098301055530e612d8135067603e4412828b0a7e317c0c38f5d007a3242606c0b706a63032339c361026e0d7c0888319075a073c03180c288bf2e640eacc39168e0754654845f0ce533260488bfb198f4304406c6e50d8119ce613867318ae331c612856d0cb2187c0628255032e2032663c0c504aa36ea339c339198e32f42b686590cb6187c30c85fd02d204d407c8c731992169c3398f110a49332609a833919923c4433e908f0a4a12ac6004cc986720c34187828b02de423c29285cb0afe07c4252814a998f03146138b75184a15b432c861f032e36c4661c18f160d117e22f8c24997b0b741688b8099770a9c1808212997305f47ce4c8d8c6e31347be4c5d8646097c2e98319051e072407782190dd61acc62e480d9b5e06bc6e1445f86ce13c4191856d18f602c432d85a70b56117c2f085fd19720ce419d8c57101a32ec2658bfb0d8a1dec3e486630b0209547b98c8c997702c42d387d10f9e105a65cd0490c4202c42d5836718f617f42d380471e5615b427881371e22312c3a18157024a0fca65bcfa700063e925f5c33903de2faa657c3390b2605fc1004c4b816216ac2d38417008e312a654cc991849329e19c836104b604d407c882506320a2c0bf81ef0296136430385150c5a0b041618ca580ce066264ec607051d326e06183ac98db315c58a8ac713f20d2c0e58c6d17f532662b686230cb13256168836c992312840a54c799e2615746314c679dee053a0eac1d518491a8e12d85af06ca093c0e68eff189241f478a41d598722d1c0ea86a3046e16bc3808fbb18b20c8c3bd869919120db2351c24f0846187c2d790bb095a12ac2508c7906ca31ec2b683230d46196c2f085fd1922325419d80f91e22052c64c85c518ce307c21283a89933172421f889318b615fc2924c95992a319c60f85c907020ea42c090df0cc6132c3e74c95887e2f12648c7c915710756211861f0b5e3eec2b683650b9e172c21f8c910cb617f42d081d518c53246211861f0b5e3eec1b281cd18c5323e1a5834d1431317677e8c5c8e8f1a0c5e9419d833a1d1c03183ac88bf117c3a3806702ad32365b68c8715f9322e1688ad899130b445ba4c87831e0b447234c5b86260c2418b8c5a9907097c2ef4c81851a0a3c0208186901b2024406852498ff17f432d4c7b84be17bc2414c798c423ec263bcc1f18ce0ea2639c2d110b1043e278810f02ad31be2788c6e8cab17f432a4c7186723bfc788825f0a4931be090815698db426435d42a184260a840a74c6989ba052a60cc6331831319e60f800300723cac1fa4c65816205a2631c22d18a2)) (q (ReplayFast.packedGroup 6 0x4ee0af813b0c0a0cc47e78db918222c1a10cc3531dea1ba40a9821909c232ea608c215184e03140568a5f13d20d4c09981cb047a0cac0488c4118221aec15086ff1dea2dd412b887b19953106195871d188111f630a8447020a11f26dccfcf157136de40681e2851306ec72742838d8a3dea0fbc35b06ed04ee0af8283066207dc12d828b01fe0d547e7812902423e0c16186330c5a188c0cc8607001a142c29881d702760c620fbc1f705063f3c7f5835b195e309c0628b0705122dd26d8c5370a6217226d1cd0319e606ec6854289831e0a246d78db11b4a351466f82d5037604946da8da30b860a7c6db8db903c2192c56341f782be3f3c141833106b607dc12d828b01fa029c00681211f06406416141f786b602341418fcf1fd6309c65780c5160e2dd46e5871b051208cc66581f719da29b26e5c6cd0d620a2406f471b97ca063c16a8db08c4f16ac33c45898b4e1622144c18f1b6206e46d2428382be3f3c29f8289030e00140018037007a3cd400582830eae05bc05f871b184e189c6e581990ab218cc33c4dcb858218b460c86070b4e3db425484a108d5189e6e581991ea6189c32c4dcb8582192c6e48db3035e06b4674471b8a7e3f3c0c38005000602fc01b803d1e6a065478f8fff184e400438d8b751fee372c67181b11b611c6e2de8f6d0cf213b438d5001935a2b6453f8b1501220b546a44fff9f9e14fc0c38037007a00140018289000e3cd4119811f025d3fde0c78db5038a337a7f6c1cb0dca078a79ac35506b2065405f836f1e3f3fac79a8f1f135a29fc0488d77035a335278fcfeb1e6a063c51a80b71e3d3fae120824714fd3f7630a8fa7888e1b6e27386da9ddb3bb40734f9d9f4e000c7ce4e219fba388483c8d189fbb3f740d881bd1c153fa60d18d709e0705dc7814fe780b201741154fe5a09202c4278855518713f3e7e78ef69fc7092c1208ae89fbf41941bb4fdd99ea06946804fcf85d63f3a7ebc357049a0dda7e7c339196f0d6c65b42b1891601741584fc9865e123a7dec1bf038606a472d4d05834e3412200c40108b13bf61978efc9f63159432c4fab889e186c2f78c829f373e340b44f9389da42ea7c6c33901f202927c2c4b1095a121a7c1c25b057d3c560c780b71e293dee3bd86629ee734743308d1a80eb01d40fc4f6b99c2351c06c8dbe9ebb338466a80cf1a293d36303828c9e6b34046d780cb1ad93c7e6d78ce1035a36ea78ac0c51b5d3c360c782d51c8d117e039845f17113c0e077828a9dff114c25a4ced8d3a3bb406f4ceb99da19846754ef799022e626e1c5bd016132f612d8623058132ee2d1867c996f094c1bb4cafa0fe42dc33c4ca980ba066a653cd7b1a2e032c6e04c8186d2032263cc6232091019e85b8f25032a019c24548cd81de23325fbc1cb17ed31be19e821498970cf42fc86a10b1e3202466c08d027d16262c490248be717fc087c0ff05210326064810f119a17ca468c5b50cb523362fc833d0cd6128485f41d58ada0fd2087c0c905de043c0ea825b119a17e419e86231f7e19aa466cb1706c221ec311824306962fc416182c10222063453680b7181a1b34376821b0b463eea0eac0c903aa17cc33ac5f90f1517ce0878be68a5716040f441d583aa03242fc833d0cd6129c35082ef0b1e14ac0b4904906ce31bc30c8f11189514ae35085870b1e17e419e866b09420a44147816f061a19ec4558420882f165c35041d5989e03240878b8303aa2c5c12182d10be507560878b83189e2c5c12189fb0642105c0ea86b30e1a325220bc10f05de3bdc46888cd02d20a0605885a7082d075607780ff028213145f740c98502096c0ea82e101f20cec145810f17ce137c0a580c921290a060ea810f05022f9c7bf81590b5e108c85d861309c213b462c8a5f16ea2f645ef8447020a1b6a140c1d501f20cec0878be709be052c0ac8ca70f16085484a858118ae0234627828116ea0b4c58a8ac714d60c7c0e590c118f21b7a140c58118ae0234627852b160e32dc1408ca90cea02dc6e04ca981920a2a295ca1914121c8429590c085030a040628c271b91329e5f38c8d8b2e4252644c15914d931e677a80b7187f0a8424e815298733c1c7b24c3581de03fc0a0813f098a024455f4c1b86921d7c247419d86ce13c483f819d183520960498eee83ab07541708824933b0c3c100482583aa05a412d811106be02c411083ac83ab31cc0ea47478642092439946dd84960db20eac24b197a313c08781d50be71b745f3833d1efe08542f946dd86da1c84190899c8be71c3435989e906423104247871d156508562ca8f6683ab043c0b48339026e0d9c05890491e22169c2d58be70b2e19a42f986031919071e190848e821f043c17082ef05920c8c32f826703aa1a0c5de8b8100e60d24125836d0e221ac40e389f9067603e43a382150e02322210ac159187d071e191824b17020d241b687110dba1c34359870b0dd22fec34e848f158e02345e9833918ba166458a818f038e05dc10081c9042a30d42d180b1187d1d1e03980df01ca023421a874702951a8e08a83b50915043e63c86a3021e209465347778eee1f22412c5af04b6209419d80f9051614fc61c800b030d329e0878c7902b2329a207c4350716103a653c3231913092c62c85af217613842768a5f16ea32245ef836d020a319263cc10f18e7) (ReplayFast.packedGroup 6 0x3b1c76983cd1a5d445e29c83a0984314e46104293861a0c141494a37946e445a897c38f004944b601284b4a257017c894c03700f538d636381509c57025404889889c27096c71a4da39c2644a471581a5037a368a894ce13038a06bc6d14e2b99ee06c47064e139c2638ac0d081b91b4538ae72d81a31a49384e7158e13035a33ea893d127225206940de8d08a25333e40d88e10a24f38e469a81a31cd9447629e86069ce344747384e4f86260c24149469f867205fc29881fb0d3e0c4c09582929a3334647238e4f038a340268cd1271a3206bc6885127836206b473f51258226121a891c5350ecd296625e84bb14b129ce11e8ae6920b2414539510d81a203546974e719402283c11e88f494e7443453982471239082610682091ce1241612589049d2b084474a51218a2a14243034f4d82de05d47a6406180c20164097511fa242092c88f512191de08fc47a511f8482283a7a6c5230a223d3288ed11d13fa090c476511d84760924477511b9af6078470f51199402091c47a4a3785ba0b4451b5117948a0b5451642a7869e0a9a5e7c4bd097612e45e75115851e174c64ecc351939241611f82451209444e18f8323123144462718478a21f148428b8636a21b090411c890aa2173fdc7e88bfea213003c0018100841f0d4c099820e9ed717b47b550698a42143c306503189ae40c2830c757214618442154f7b894e41a40104c3989ae3dc433542a58bce3dea107cef50dee1bfc0a7820f05492d3609a84df187120fe41f906116a920fe2f28b4c856f136441f4225844a0ada6eccdc90c8a37627d4cfa91b91440685591010a4932061b381350686320238ac3490e29441e7c381890a7619a2320c0050c8144160968e209e0f001400180c08bb33c1c2ec84b4a2070b5c16d8ba4a203011c00c80bea1ff0d4c354426584ca0c622cec59d21fb17d43344de584e209bc6f250fba0ba428c33350f99ada33540d88d7c85530d441668259055143de1728376a1eb176c13250f38c2643c612c90ef86a20aa2876c13102662632811c4d708d109ae098902304d60512052c33f014943ae2f08666a1d304b41f94f4b825a1962698c1a51a61062e82e90a30c22062c82a8f4a969b178c5a650e7a0ba428c33442e7866e0d5417350e584b23dea871c337132909ee18e827aa1c30c7418f8a8aa19f186c312908e840f081c15250c983960c943464c0b8b32302a85ec3290cc50c0e12c8302a17304a40a54c178d921b3434686ed04ae305c10950b58596308a1cbc01700220e5a38ac2cb0e293dee1938f7b1fed42b67e88c0ca157005c00880be811302241fe50a78c423f2a850c2af08d941862f38beea0130d3c830447181de11c278bc3271fee3c5c80445dd8bba11441324f0b85e20dda2cfc3410b3e3d7478550858b2e3d74334507da0fa2cb48428b1ea0fb4284842907ca1432e941678b60a13b098c160509b84b209e284cc015000e02a227ec34109f90b9e1738376932b135c4ca4f7b81e63dea84bc0c302ad421e2ca8666a10b0b2c1698b52a0fb0b645c04703a1561c0a83dc0170012029a2cdc4db0b3541e6184804ca0e304441d6452b8dc214aa834c5812161419619b866a8b37166c826c5f50ccd41062fb865aa06317dc33346418006030a135c26f04d619040f15023864a408a136c26d03c540b66098b2ca04b0d2439050238d761b0437f86e504d30c0413481e2a03b0734787901983f6404e01e87b6a00b098c2f68f98843b0874802421b806e062210bc21b05fa085a5b3c629022e2d9a800cf2d095e3de238ad0010e29402607990b4a00f154c62850018e1e0db27ffc5fb0cb53fde19384c501e605025ffc35117fd3fae28486089b5701146d54fcf8d7e1bcc13b42a9820a139c154908502a13f367e68b1f05ae2d827e6c2cd05a22cb27dbc09305053dee78b827a993700540078c9a9ed717ec292428389960cbc141869c9ebb07fc0fd8f53807a3e1a77bc017001202a201dc03d00760a2a05cc0b91ded31a66e88d95019634ba302c14718d103f600680030155032619e860509ae19ba05cc0fd06ae032419e825101713d2e26a842f095e11c279ac6bd0e41318628b855518c2007a798c3b307e917be1a4836c88bf14d4298829081933bdc064825101f9032679885ef1f9e099c064812d1546091c5d3845f1a2d3cc617585ee9e5b0e4c7964f1f9d0238640f08d769c834214152404d84620134116439781820e5a2f7ce411ded064e12d85fd0bde064a720c0fd1b970cc47984db9846208ac2ac819a9af30cf48484ccb89aa3d2a640cf11190132ee7ae8f6b0196034c6bc4c8189be04d484a8fe50aea02c207ec0fd05d63bda634cc351f9a0a2a62bc361214130d6145853f051d03f607e80c901fa2e62613cc57184e2ba2181c6cf060530be04a858303cd03f60b180fc984f090c11e8aa283d320340f44c17831a0b0207ec9e9190203f238dc1cb03c503f607e8b988277188c16140fd866204ec1ad81f7046e057c0628c2701fa2c1c6dc81cb182e096c5ba8caf0e3503f6613813102763f3c07e825704b62c1c5ba8caf069e063c6178ab90656072c37f8c34988315b432d4c3581220cac7e786bb0dbe30d46344c1781220cac7e7828d051e05dc6db8c3481fb0a3414780fd1c82196a09dc13b1ded14b6202852c98230cb43e48fb7182d)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec40b3886a8f6332ac461856d116232ac22184eb0e5e23243ed8683064242fc44e8d1310660b743d88e3d847e1d7a3d8c48f0f61344e1a3834b0cfa16bc41947db8d061f6a677c24d1e31230e4618cab803a220a464c4d12021230e1c1838108860fb243cc07b1b451d6e0db819f1cd91a4674c8e8a8b0b13a4243457386ae3e22294c4d10a3b13a427d401d803a0f04009800b00f50e160d38e6883b70f14742410183b6366200ec3830702344c00e91550b8e040428e81b5070914766898381070600748aa850f0a2e171c0808cab0026002c71e851d078e06a4732451d870206a47304385803a0e0c1c091911c65040600e83830702011e74283c71d1500c627684b4803b00741e085170a1e147200ec0470cbe344c287801d00160e041c28d29119217042e385bb212a1a8469b8d171a72062408085290ae633e467781dd0b0a1d6c3488031036609d469186511a750e162fb88c2808f0e1445583c10a2e143c023851d8ade2322023c0470a3a0d6c68988c90b8216ec8c488138c9619e228ec68510d5011e02388791a2623242e38d1704961ec2023cd130782147428b850f0a4223242e38d171f22011c3d8824710253e4668988c90b8234dc1c08d29113a102c66c800b0032058c0544f27866207da464c3830702455a461c381070e408a047c4ed011d0e164648d13070a0e1c4614d1387060e046898d291a5a0f0c6974d1387060e0468983cb07a23ad2689c38307023adc1e38ec691930e0c1c08cab180d230e27c84f70969210e1278f268fe70cc48ce408f87060e1c047459f87060e1c04787f2882f024c82f42b38f4e02e442142879a0a344a023c56f0016011c2cc8c071a2e0acc67c8f910f6e342420b8287034e348a143c3811a520a1c8158d3b08de33bc8c4845711850ace1c18d2d180e16640bb81b32282348c0cc903f03360acc7ac8fc50b3e34f4678848b231211dc4644c45887e3112814c4eb0e5d3a6674c84771bf13e460b88525008e002c71e4f1b88d64204236452d87863e442964d9f8ada0fb26c9cf1b09e9119e02090288443011423341c3888216ec0e180ad1b2d070e0e18441015a33646c98441015a088422080ad035635ca6c9c443088202b41108d69036e359a6c7c1dd1acd35a602e9128844316fc6bd41c3888202b42dd85bf0442070c6be81b11ad9070e0e184410b7602b411081a91ae9353e29e91828443110405685bb0b6e16fc2218f370442467c6ce8d4f1afa364c06881b5037e35a46c48f45103a363c6cf83c70cc2389c4b1519f838635ea8cec2ed1e79466e3258fae841f0d3418e825906da083c38551998b321732848c33d09a242427a9c2871ea5465e14d883482f707c43ab4031806205ea8cac6b31df9462e8c58ea8a32703bc2375191878e38c28c7c4e920dd37d62668df508d133f68c78cfd1a4e0684686518fa31e06e40d68e14a31f38b40d18e5ca31b01740cc518b8cc23ab27efc3331fbd462669b86611a75461e39e84f4891b133c24684faa30b0cdc3345183899a3bea8c0c2f1188145fe2ca9030a2fb0cdc10a516186ca19e28afc551076d239625f9161097223948af8595206223a425b90b10d0e23722cfc1cd049e167a8bdc4f30ec545e61938140a087065c0ca8509208506160c18185000614240cd4cbd85c632f223ec4e708f932661718c988b3b0d042ce4c4386a2310a377c3170042160418581fe87231bbc1c84765864a1d92399c32b0e653fbe8a48e911a2e06c47264fbda2823ef274acd29079e34d26ebc28d202e0a2a105c2091b66375c1058dc08413082474a8e4c9c970cac0a14d1f822e3fba2f9c2ef0be509763ae8a9081eb03d412e4d159a2a068c7254d059a0a39540d48d1e9a0b06fc6824d139a2639240d68e7898bf02dc62f51779976034406680d519ad45d60fe817f0add45ce06e80db199945b60068003014d45a68b68e8c994f329c610d16919ce035c6a64425884a30828b8c2bd090945be0de81a31cd54436886916d01ba339a0e0c1c11d22345c0e28e7ca2db44346e8516ba2aa455e69491571a6945268a48d35035634228b4c0cd01a233628b3c30d060a0a3200ac015000e02aa8b2c19f036a341a8acc16f22b132e619c81fb197207fa8b1c4df0cdd458625e84bf11d5454e8a09152a2bf12fc25d88e0a2bb0f4c75b40c98b2e0322692c4bf0ea134666928d18a2b70c840a15155a2aa3aec1e38ecaa2b305cc0fd5157878a34b28aac3cd07a63ad289bc4bb09722e3288cd119049644da8a9ce7d1a2e06e470f425d88a209728a8c4bb0972259a8a7c6c30eb93e0e08b8f828383453c0df81c11a69453e69181c31d4d453668a81ad1c95452e2988535051945260d481c31cd9451e29983a6974712f425c8ba29d5f37ec75782a31cb1451625f84bb097227728a1c32b048a1cca7dece1f1c9a068c68b4d259f7a34940d581c11a0534967de8d0b034e3492659c50d196545068a08d09033e33e28a0c1b50352384289fc8ed11ae1d7447c49838126260a89ec3a50012149289dd13b0f1208ec3c2513b8492090c3fb487197fe21c2778c5110a3e168212ec25d1de1200e284880293cb12f425f84bb13c944e657089a5091e247289bc8ed048a44627ccc30d1f3102fe0028003017d30de19c8c36a26b113c315848893e712f425f84b913e544ce359875ca263) (ReplayFast.packedGroup 6 0x1f060b287c0a2af002400b908322ab0854055508ba106212c844c7b5012a1f1242ac43d09f5201622184fa8f8305843f5904102c21f043f2880510aa1dfa820c009002e029c27e8ef690ab2154841878490ab0d3442591430f2d201641d81610f821f9400480172106029c42587cb069a21b442a8721100921b638686b3038e222242ac34d063a05cc0b79089068207e42fb823706da1c343598ff7113d212e268872f0882165484547e582ce219a083c1071c651f0641d87c102ce0b5c3f247c1907621540b38f6b04661f04436884a8f8323247b5816705921b2435987c110e340c42e0904090db0b2c42748559076232418289950a46006c8aa845309a219b4188851f002e13dc25a841507f9212e438884a8f831f0416587bf1fee21523e0c7c11fee21b28aac171059211cc0b39141909e0b2c4334473822e11ca89ec5f71df544a60b8816f1b45429e27690a6a14b05d40b7885b214a20d2419c24f1065205609a83431e211f863f080b71029449640787fb0bca2042887c4eb217d43fe18282bea1d3091c12582410ffe1fdc1ab8396a1cb1f4c048880ea1bf187c30c8d0b2061436e16590f09eaf161c7ab867d094212ac33683090afd3d5e182830f0cda12942bf4d4b98323d5a318c6311f29339616590e4997732ec8bb917319ca035c6a550d581722582869c0b912f902a600680030151433e3d38f450be5425e12d82e1051d423e32e84c30e0916ce30f85b322c141de081814ea0db14c479150699ee219ea82fc6310c56149281fc0c51a8d40ae2728c5e83d302440f482f6a0471c3407791949f2b13b433b402389a213a427d90310bee460c833906f0086008a461c8c302813e4627584d10cf63dc433e490f898a03cc487407780f201dc00f4f8f8cd61284253867b1e2210827b8c5550cda15d445b4f6b8c461cc27b2c06507713d0e2ba85570a493c9e7c084630c1d19e62b68652890726548188307060a120c33c85ab1a153c6627490029c6b139471a84f48cdf384c31b4425807e10941d4853d0cdd3bb62bb808507f9002e005913c986f002c61b4c39801630e274cc00b1ed539fe00590ce8327002c0c94c71801631c262dc00b18b50a0600582809833002c60c44218016108272dc00b211d237e00588de97f3002c5fc476d80161db208cc00b0231345600590da9a17002c86a4cf78016437a655c00b21a52ff60058f949513002c7c749b780163dc238bc00b0e2d22de0058f648a4b002c292401f8016007a458cf3f0a260ff2455c4ed0c4219da446c03907452216339804e91072a244db8097167921ae2a98ca890a743243864419829611ac236803f0a7a10641d248239ef60c620f3c17903cd102641184091b2a10146c644098812102c75b48239daa36642038ebc900f0b847a1476f89d619da363c3610cf9075e1ad81d685131dbc14481b3036e067c72d42898d8e068414447f986b619e22cfce3722ca3452005c00b0b3d1fbe0da819f036e342a3cfce0d1c3206a467b46c79c8e069473f457385e23cf21c3c24702f23582132c7610cf5075e19b8376830f1a540a9413b849a15ca047c3311e3100760eb8264803304147d3401385d204ea005c01d0016061c1b484f30026006438080c302b2319c4558caa803b061c005836909e605a400e808f070e22dc1a1821517f90e1e4558882870313d4395874e80170e0445890950b2e0d0c10a84df00160064055814b01f20e1a287c36511090e060c3836909e605a48248eed02260444887419986ce08ca0c3c3810f3e3c9c43587ef0d8e143c005819904a6061c1288253046e208c40380b706a6072c4438e990d52223436680730dda220c109843f0a2f068c71b41998032004c06085171f2206644118241016e36bc3fc818f03ee0b944294f9186b616bc2118885045e1aac7c4c30903ed1fe628b80130332143c005833306e2061c3fc8da71b7606846d747f9848e09043fc4f2782be21aa776c0130032367e27883670e02425a363c4e50fdd0e0e36384f487033bb44358f270f3e10cc1c183810872367c4414f27a2fa22c645b868111613c6617683769ddb3bb444642df85be3c9a776c4370f3d3a660a980b71045344e2ca9094997b0d042cb866898fb0d048364c4586960db21c3c78b20d203ec1c34bfd8016006426f8343212a165c05590b8921f3fdc461d07708b922ae2b68c7c914b1c34390489d89ae224e2cb90b0910b16bc11848338b2e243a3e8c35b04651ef61a1814a8277096c1b0813a8f770964167861521dd1ece7128e17035233fa3d8c4ef22490e1e1c0838709ae11aa3c0c355057d14862b685d0811f1484047886a8b3f1ec445542b38b7e02c2047c15f0fde023c65582f1056622942b686590c26188c154885285670074441852110d61ec41598381070615b41f6843307e601bc62282f110661e043de8f3d02be1eec2cf87d10f651ef619a83310f791e060b187808f67058c3d947d1816e1f423ddc1630f7520ce0af88330e9a1acc3cf8fc9111920ce25e859f09e91f4612090fe8f4f17fc5fe45218f62148413386850565148632f850f070614841c0838710661e9c282860f188215b487447a790661ec41c183810d0a1f442b683f307da31143d3806f0866224c7e4824b01263bb2419c7b1003a1a14442459f89c21394271859e8fb70d8465e47b182ca)) (q (ReplayFast.packedGroup 6 0x420c3e0816121d2204416482d105ba0b5c8524811a082420c3e082150f9e04b43e9c7cb0fbe355a3e7d083208235dc3ef908a8f87114c82d47c189a219b42e288c88f7f12b43e085c509f51ece41281c68f5b441414447a38b6e1714117420fa122083a3bdc1370f451a5681580b70d2918261748b66880f1bb410b422d86ca08b21afc2e90581030e0b8817505d20d7a00dd0af09f5002e00d80c30a3e14642888523102e101c304877b099a112407f846b0a3a40a4221800a8ef7144440b85230c0e006c20380c30c120b2427483210e5e1efc3d68683112a443c8a1882d101e08fc3bd902306d91eb6190910f106238f43e146098a22148c3048de50f661eb43e78683109233947bb885e8f9f21146728f7710b51eb645f86831175101e40b84070036030c3e987cf0f591f8e16c82d310691f3e341910f0f9e20b23d6c7d3221e20c412187ac8fa71efc28885230c1213a419087d311a6212416c836d0e1a1acc7fb88bf230603bc8bc84c911311f4e28885230c1213a400481750d061cbc422887b10b609641658f1711761334833851d08860e923dfd10f0fa5101e40b801b09d2030c0b88407060a0ce47c181610fc61efc44488d310be2044169873311331cbc44c48898036205c203833909d2030c341872f101e22548878583105a33243d447bf902e101c182816106721efa40bc01b041e0bbc0b78519002205d431082330cb20c142b6828b1e7e04842454801840217140fc47df8122024c400401b803622cc34188ac8faf42b45fd47d3869a0d2c0b087de8f9f090c3d4477b82ea05bc7fa401ba052030c3e78311060a13ac10788b309960c8428f817502de005c1fe801b05de17cc8b3828b0bc203bc77e86c50ef6198c2c087d28037083c00d852302de13e42f98efe8f9f006c00884eb041e147c291816f002e19f48148ef707fa17cc22987cf09f216fc89647cf8a2200241d4820f0a32148c0ba84fb094e30dc77887ce8fa7144400483a91dee1f3e20488888f8b111c48747c39132071c3d647bf846e0e5c89d47b986923cd45fd440782ea05bc6bf40c38fae0da428880090fa61efc40b80c31ac21a143e7820f09d6443c177877f0e5e1ee43e283a91dee090c3e1912902e2002400882d1031e01ec6b78e550886101c72b47c38efe1f5c004801102ea05bc325856d051a1f0c03d833900e609547788f729ac305bc6b040c3902e1f5c0b780c31ac317cc70c40c38fae205c28880090022148c00b8d610c1e0bbc34287cf09d6443c39786590cee030c77b877f0ada16f42dd807b1975358640b87d71ac20bbc70cc20f0d0a1f3a6b0c657102d1f4e3eb8d610d061f4a6f2c12b230535fe14580ff1e9935863eb86851ed61f3a67ac23b06d9205609b881490db04147ee484189b6421a3f1c34d06921f8a40bc7d30d061f5a40ac3671e21204e0b88173227608b62d7822c8f0313a4397442786da1a1c627437189be1ef20eec17102de08e40c781791c1500961ad8024815f10fc2134025801205cc0088175002e077419b88150632008401285811ece02ba0eec1dd02e600440ba8371102d077640981dd108220444368781101d21060b8816f05111e0634081671011077640988410f0205c40b78289066a0cc483d81dd10db15b4004801100f5205e18c813520f600920eec5110a4605bc304881719ea35840ee886d1ac535862c0816f10da3c7a67ac16f03c2077c70c886d8cc219144694817902e07840ef8e24902f35ac0ee8d7e90271e04420833106e2204c67a85110a4618240b8816f224a1e0a409c371066a05c4004816f002e33d44088289014e1e1440b8d570cc221b43c185bb102533d619a8009002e33d40538d6099eb05c40b781e103be33d26b0c17102de355c0ee879f034e357a6abc17102de35b466a81a31ac121060b981750f820c623d9c7b311a621242f388be8fc305c40b791528f67355c42085e310891e060108f110fc21e023c1c7b30f06394c0d18d1c9b0b38440d58e388f030cc41b8878d1b0a05bc3c2812502f21e043c782cd1c51361619883710f1a05bc0b8828902e633f42da822d0f0a1e240bc823919eb33d43cf81ad1c1535c63cf8d5b9a22068c7234d578bca17a445d47e180423c443f0881782be43a23f4c17102de38dc6b88d851ab61fa46ab47e18012004440b8ef10fc2170421f807b1bb305c40b78e208fc3205c19a8009002e029c0b8816f0fc20dc44368d019ac235b40d08d7690db05c40b7859f01b2344467a81a11a011f861b88ef10012004403d8335002e029c19885110a4604a40af90010c1e46040048017014e00440b780c1072e21b43f08dd91c6e379473d4dd99eea033c6f28d7690db002400b80a71a8e3764872481782e205bc7118e5106e2068474047e984de465a3e0c0090022005c09a80a700491e8e1ac83371e211e0e0da819f1a1d01d6199800902e605bc00b825300ea4562107c1670f8222cc10788670496443c11f8788841f219c32e883b0fd205940b0877f0f0613ac7b590bf0f1e1e2412c82cb041e3c5c08181050f42429c3d147e98fd205943e547e990761fa41a6886c8fd313ac7b590bf0fd20d241a588168fd30ca42758f6b0fd21acc386836d059605843f147e99f921cbc0b087e890db20ec814832905ae21b41b6478182e205d43c05173842229e28b2c2591e2d) (ReplayFast.packedGroup 6 0x1d0a061c009136d02be00487168093002445b40458012149200fc009003d009615d866a802f0c1c33285de8023011434d400b815e12bc79640098016030c02487b5004a1e4c0b7800b01861ea400b800b0d0e030c3d2800900222324221807a82df00440048017009205c40b781750ef60a220bac12d002f012400587b5004a05c40ba816f002e38840f981b50ffe2024343880f045a0d7c1b187f70ffa1f3c3fd818f033e382c328878304ea04ac6ef41f38a321444107856f03bb110c46441b58092002c3da8025018605d43c987a50d0e1ea4116835f06c61e243c781dd0f19005e00580490f6a030c02480250f2609143c2400b802e002a03ac1f3035206d46d24017809201d4012400b8a3e005c0058522802f147c2a3823f002e13fc41345478a3e148e00b881904821e4a28fc04902e205bc70f8e4d0346068468b812d1cf901d60b1807489ff1a14418435f86c20d7a20ed0c7083a39d40d18d3e883b06f40d28d0c86e70cf4306436385de312a1afc62306bd0cd618e87bc857f0b5c8a14173812e331c3ae40498092005e0b981710b5e0d9411a8011002e1c04060414998f205a2024c149057e012434288a68093012445942bf8092002c0a4c14904a6219a0a4c25506e61e6c28f85190a220024291801702921f4c40a80a722020cd431e82be866b09541b987d30a46144428f8519102a440400480170292029c1ba879b02e205bc19a87dd016e30b461581a118650cd63e58091057f0afc6074201899a2012005c1650015052609a83350fa501260b8816f04020d8c0a484d1083a3c442a380490cd91076061836309fe1e4c0a4820f0f520b74268820102e205bc1a3908322ae085433687850f2e170c8a18da321721dfa0a4c36302e605d43e08363083a3c440a4879e86c70804061800902de005c1b98341067a0d0c3c982550f0a029c3c6877f05ae05e46b180970f2e212c639414986c6052412a420184020594100837502b21e7a100c7a101860dd43c987a904020954343910f0f49080682082008f43030c1ba8793046e030c3bf832105920ba4177878f0f1a41041a4820106da1e1438691430d661e5c7fb917f0f411e7e3cf81690256137c1a1814b0686002400b8c8d22a91e7e0b88009002205bc0b4879f212a22542e18878912b0d0c0b8800902de005c646856d042a368c055812906e11e7e06187930f4a1a1c3d4419f82e205bc3cf819f1ab501063ab804108dd22267f89170910f19642de867690ff41fc85b867690f7173c2ba85d0856b0ae415a831884c3098485944678a82119a436c61d04c60b0a42fc4ab09523de44668f2c8ee713ec095877290b715a47ff484f849e3c3a424c34322c52116298852f0ccd11c626a8c6d08e120ee2ff8c41219d20de7dd82e90c46169c2d58e990cad120e86f82e38bee120a0c9c2e30325204640a88108fd70d3c3f5419f846e067a057c4d5015d20d61a8886c8a3b133428e447385d211ca419c4d7227920b61998fd6904b133483348238a62466a410c30f18b5106e20d8eec843714d410d458d8b1a305240bc3e11ff509ae195826a85430d3c15043918e260e42409c55d18c10aae1a782aa8c0b0cec302419386ba064a408c1371fc91fae11f8c8a8d3f14bc34f4715863a1c52134c2f504d11fa6276905f0cf51f9627687e3866e0d6c8348f6c8fc3073460547df847a1a521afc17502e20d7a3dac3410f691f4e0b9817506b60c623dfc3650631067e0b8816f0f3e067c0da8d028f7b0d3485a8bfe84f70b2c12c827a8f6b165c8ac422d82e205cc116477b8ada01ea216c34110650e5e1658732857f208405b87ea840305cc0b783410b2e0802061c0c302930d040b9816f0b2e080484a90408223090c34a40c38012005c06180a70156052410a40c3857e030c45340e7825611aa061c42d0f7e1ef43bd839709b6144429180e7086610e443f82150b2a0cf41a18667085620ec3e585e10726183444f80c319ca213a073c7bd01ce0e5c3bd8d130f6a0c840088017102a412419e86130ff6367c08181110e2a1ff2073c0e7072e344c3e540e78f7a09243bd842d05ee024436086b10fa60954073806f1aad1f4e124809105ee1b0435880e700de3494059817102e60d8c11a822b0b7e1f7a3dec42d10cd1dee15f842d02d20d0c10a8396885b45f41cbc7bd072e1f4c19b877b06de3c4425390b10b8a0944855842c8fa71ef415f82550fa631ca3efc17102de335c7f48e368fa71ef41cb817102de0dc40958da30b8642523e0c36f104514b6272888688630c9c24743978f7a04a41b88397025a04a43e0812508620cdc27fc36f1ef63c42218c171001200440ba816f04aa3eb43e78d6f1ac606946c485c30b8e13fc2188d8b0fd2360c2968d808f9f450441b82d110691ef601287bf0f7a04a409687cf06e20e5a3e7c17102de34023e0c17502de3fca3dec0250f7e1ef426f87d28f7b00943df87c10f7a1f4a3e0c12b0fc11efe12582470ffd0afe0b282bf0fc90e5e3ef9088857f420c107817102ea1efc182833d0f820e5c16487cf057e0494275867d119216ec2df8dd88f9f1f8c42d82cb10890e5e84187bf060a0e5c3e0c23710250e5e3df908306d20e5c8878254872f0c14820820f0a3214440b8816f02c21eb41cb856f2156110c4258cbb025a1f3a3dfd08309a219b43df8f1106c2))) (q (q (ReplayFast.packedGroup 6 0x1fe42f98741066e3db425080490ab6153c30984e106f20d6c38b80cb0f9612fc098837b114602742138cb1086619242e78375192517ce7ab874086f31d042858509093e0cdc2f9851f02e20de44504741916a0df43e58681115d1cde2b585d08be7163c8c2458d89ae030c333449f90d20df43e58687115d109e06587cb097e0dfc1bd8d9322210df62c687cb06fa138c27284270fce1f443f8437d8e6e16343a0837d093e19742c684750fa21e7424185f310dd127e2c687370e82228c3d287ec86fb1f1c06581310f9612fc1be837f093e1b444518bff0fd91d060af88688e6f2144382c2e90c463eec1b084230b56169c39b870500891cde2b486588e0b21b4652909c8c4b188c62b84a90c4a3efc7dd85ab0b4e067c82680448c4b098c7a445f38bfe0de61bc883c8b1b1f2c34288b50b1a17cc41e85ff9af21a8419e85f9094612842c785871f1e0d7c18685df0cee16ac0cf45f391420de63e580cb1fee03cc35f873506f1163624187408a830bbc3d385f30bfe150432b8c4106be433c2d3858d0ead1306312861b00890e5e11d839688b7096416782a482af169c7ab411989de04640ab445983a2073c82d442786ce08cc451400b887e002a1c0c4d91df50de61bc837f0972116a065c7cd0702032c38287d30fb2233c46280cb1196032c26f874310e613b41a1837906fe085464687dd217e1304405878b1eee22e4414831f0bc2215c11d845905a61cdc34c84268fb31c1445787cd0e0a1f4c45a87d90d0e1f3426f874310d11f7684a878b0b0e030c318c5ab0c611f661c088a28fa71f4c342868102c621d23e9c0cb1196058c34188728e0b1f341c087050e82228c3e3c7d110d11e7646387d110ed1d0645a86850f951c160da88a30b4b16ac455442586ce3df21c0c7cd0f961c1444587050f3a138c3a0843709760e0407d842506f20dfc1be84f51946327c2d2438189760de41be838106e11d0645a81630f961f4c27187410cba1a14432843706fe0df40ac84f50fce1d2c09987068f2b0bc45994741819612f426388908983032c3a088b9098222423a0c4b90976223a382cd130f96138c3a081630f2a22d43e9813306fa0dfc25e865d0e0a1d340b1868509ea10cc21c800b10c51e563ca81630f8e1f2a3a0c7cb0e821e540b187c782b21a143f3479582b21fd23a0c7cb116a04cc271865d097a19e404e8103020a184c3ca868502c621bc3a088388f2b04cc1be837f0cba12f424f86d102c61a143ca884d20561f1a3eac24906691d0632e837906fe0df426185e90e811f4e34287948edb135c3b644258686137c212837100860c541d4853910911f3e1f48eca870302341c0840c8f97032c45447c7900e206a04ec37f06f60272065c167019621a233cc37f06f619e223dc47b02a11f068b683b8819740a406547bd89d23f2a23dcf6908f51ed62f5822c8197032c44547af876e0ee428480030749032e0b280ca882f0e9441240cb8196105a3cfc3b720d61e7a20bc8810f3a105c3e647ab899a13ec25485f7206237d482b846c8f53156c14a409d813a40ea20bc435082d1e7e2d5876e8f37142c1fe431186220c2c29246c58bce243a065c0cb02c21fb233cc09d0e7611ea065c4431192032a20bc37906fa071c26484168c6b18d424543d9899e2152065c8b5019605943e640cb81961e6c1ec80cb115e2284451879d09d2132c1bc837f0e5e222c7e486bf0e6a11642f086210cf110f614d8e6487b31a0c0b388688197032c273813302ca059c36286b307b21e7c3d787d910ee071c26283211136230421e885f0e5d0f66359837906fe0dec1be87050cba0be46568ca30f5e1f640a183d907ba32d406c8c088d8b1b245ff8f6b10a1032e273813306fe0dec1be80cb11aa19743d4885d0f7a1b2439d847b08f2040c30987b5093e1b140b287ab0faa317c7e48efd0d3a20bc44b80ef011a201c21e9001108e3fdc45e47b58f6a23523dec8d50cba04cc04e87b5899605943ea47a989ce1e961bf837b020a11ec39f86d117fd032e1bf80cb0f4318541a881050db5032e065886102ce1a0c42640cb89ce04cc1bf837b06fa1e84065865d0e0a1cec3d240cb8f42139c1bf837b02ca059c3d787d910ee032c3d2c4790c261cc2065c34d02660de41bd873b0e7e1acc04e86d122b632b46518153019e032c1ec83dd1a5d1e863cf81650fb21324814889a8f3f132c263902902ca1f1a3a0d0630e811e6e45184430a391d6e3ad8d848f2f1a0c869479381722552055c1ef01551e3e05c897e8f1b255c34089588f1325544bf85058d0625f2226c1cd049e3d72225c34f031e0904109409d86fa0dfc382400b8726135407d85050016406c226844b02ea027403b856707ed1e1641f8b5317da17a45f9477fa1aa2ce20e9c1d301151dee3bd8d23034638a23bdc1a1035a33e2171ce1103723962004c00905c5120e00484828edb00243f1474380121f9238bc0090fd11a6e00488368ccb00246a54077801201da31ec0091e851766004905e8a8f00247b8452580123e42291c0090bb1147e0048c388a3300245a6451180123a6227fc0091cfd10860048812832700240c9428180120a021b1c00918310d7e00484208577002472d422d8012237a107c00917f107ce004876c8233002408c41b5801234520cfc0091a1505d60048cf682e30024655416f8012) (ReplayFast.packedGroup 6 0x12240f587e1089e114404d814b01ee007c5fe808b02aa031433f8319044e11cc07540898af60222417c829165e2ea42f48ba090533ed459885e31655209e2d3857e9037347c79b84728fc30cfc07c80f50fc120662518f28902b15fc0224381a1ae0abc1c0481391ea2404407c68312052016402801e8cf319e4062480b8f6e36ac1f94809889e1222403cdab1f0e11a2402cbfd07f51ffe21c8437175500d601a83708bbf113c2ef47ed822a1fb23f0c14b0137026c3f047fd8b2e213a3fdc1cd049e07e23fbc43717151fd625c84bb14a51fc621b8bc68fdb043400f47e984a61f4e1aa90f6884f151c21381528e77058c0a946a78c26108a338c363084515d62db8dbe8a930d7c2d587f8862b365474680cd1ba1054e0a9902912e2151c0a99083062a1db4056910f0aea19c43d380c51a8e232484184d1038617147dc866c854b0b6438e82a50d660bec2a4467182c2054a18ac16502a7054c5ef427b8682165c2268cbc82a7151c4b8827b09fa0854689831b067a0c540a98b970d0e13845f0415394ba15d43d38b97069a13940a986870d923bd45f08ab70d661c2c17b836d13720b2c31289c4862b2e5c3438be10b360a0213dc27b062a05a2270c5af1eae42fc25084230c3e18643f2819f20990c563808b970d0e2f844b8854704f62e5c34384e10e7615d43b686a70bfe189414087d30ce215a418a915b13cd0c56359870d062a0db239dcb970d0e09ec2a3873b02d11f9e71f822e8f3b16741af473b997a138682480b10ba616ac2d380450bea2f8213dc54712e242542c78587172e1a1c3f3827b08460d7c5f0427b8c02137c63e85750f4e1cec3ce8ab714ba19d40da878b0bc242542c3858f06be18942d5867709c2054c0c386c9011a02543788371167e2dac077827a8fcf32042a347e586be45823f1c6b3038d09b6370831d0696072c13690c88fc3028400f47d386420c744dc47cb81d2000608486b700011a9e25f84bb13bd151e4b887cb0a8e1a9c1238ac48d4f151c35389710f9608941208b128aeb15d43f345478a8e059c353c7cb12e2092c5cb45478f9625c43f08547048e2b022a3c9710f961f842a38681048e2b0a2a3c9710f961f4c3f08547046e15cc18482f10b5e108c353850e8fc31f4c3e589710fc209041128b0e8fc31f4c11286810fa60ccc3e5823712e20be41208b108fa71f940b487cb12e21f4c3f082490d0a2b023f0c24715411f4e3f081350fca073419f83650fa51f863e589710fc61f2c3f089708fcb1f2c4b887010fc91f9e53e824315411f963f087e384861a1458747e184822b9a3ecc32702851f4e02683188f97053c5f1474185020a862b482ef18fd053e1508167029d1b5e0548f96829f0a84887814e862b0b2432d414f85422e5c3e5874102c225c481487a70e761f4c5e183230126071c36b8ced0d761acc21a806f1dea1c3452e8bb306da053c2b682c902060fdc6208315025d1f4e3d384330dae024c5e147cb854205944f342a185422f7a238c39d011a11c2338c34b0ce10a8634282a1172e2f7c1bd868117c11a9e7dd86a70c3e3142112c15f04490c0e12682eb1b950a865cb82a102be2f7c32e89710f960bac17287d30d022c445348ac316a22dfc099835306051f4e4b882530d022c445348b7f06b632bc78a47cb92e21e443408b110f96058c4fb47cd8d660bda3e5ca690f9a2b0a150c65d12e20bc43e580b9161e2d3c194815f14ce02dc3c88ac10396058c4fa8bfb0d763bd41508c5f16fa138462b47cb85e225c40af87910f962c1452e8ab70f9b1e9481547cb82c6279a181d02b065a072c18147c789ca2972155c18f042e0aac2d186130ff11e9e80a8a5c8f4b3f4417b479d96222b0c534852d17a11e461998cb68edb1db404a809313351db6558809113bd1d8604986d6804b0d8c8244001804a0002347c0250d1d1a2601286888e831a0c5f0473f8886404239dc34d0696285a36bceef0d391b461f6855b183d19e612787e08ce30d2456b466f84860d2c0e58bf50e41195e12c82a68c0310dc5e145f38c163a5a2ebcc470cdd15f6129808e8aeb092453945478482091c53e449f8c3e1dba103c6c90d961a3437c820688f7160c0b9442786b6224c1298cbd0942075c33d867d0aaa0b943b0437f84a63c2a1bec75d01e609640bc82cd1f9d0dee1ad85af04a2108c7dd8f0b0c3e0de61848c6285ff15a42e4404d839a0d942d7824f08463c4c02685db0aba0aec42742258b5e207c1b2824f1e2631242118333044a3172020c18320ba010217cc2f103ed0b0e2278044819713b406541f389da112426b86670cda1804065c30506161c5c86c867c813b195c32c85cd0bd615940cf4025804a0df44574025804a057c24f40258fda127c1ad85f306f200942d38716804b228c3e584e50f4a0274309863f10a217cc3a0849f06b619ec25090b10aea419425687cb09ca0cdc1bc80cb097e04c40f9867902060b0c0128a8905ca0b12161c49f06260b0a0f9c741093e42c42f9837906f60bfc0f985d705f2040c161c2e505850be63e584e506fe0dec23d41f38aea011431e854d196102763e584e50f4a127c1ad85f30e820cdc1bc837d019612fc098837f06f6109c04e911105fe0be439d873f0d661b440a18153019e1e44662867106c618b42a3876d03e615f425386d7230917ce1be88af093e)) (q (ReplayFast.packedGroup 6 0x55c338858f0cd9237e2f586770b56011246ac5af1f763172026c04d0af5234e3408b08836b425426f90650a6e15240da48cf997a055c82480b10aaa05c2466ccbd1126055c0b884a10b563db2147c31306120a3a465c30104ed231e485875d11b9083e81880090b1e161c10748c589ae43740f948c1889e3d2245fc24703cd22f67e890cc9173235c04b88ec907b16b441e48af94c61a0453048ad93da1a044f548a193421a044cf4897951a1a045474891886e25da445c095130522062c98c308ab31564652483d8ace173a0c0c253030110665fe8880827312bc20c407580ea04e22a4c5130a911f3e1ee87ce905b0c7444547fd86821ff2213c06d084d1ffe325906c8fdf14f47934391863e0e4220cc4a5083107a619581e88fdb12fc27a451986861462064c0c913651efe0ab833d0bfa05c425186690b1e067c2ec8c828ef71a1c3428bd68a07140c455469f8eba2a72301c7f712a117f619e81710cd5140e2d285a710790c0e2728a3e84bb09744e041ef8d022a9a09dc33d0c0619a2052cfab0bfa011201ac033006901b6052806d02be0c0c0f7813a80db02944568503113a01b42cfc9750d0225da281c0a504a613b47b680ed0302157c2818cbd0a7e3ef2281c0a504a60ccc0fb82eb02c60b247bb87d100da25dc340897b129223a48b2893880cf1824033441192ea25bc4a188e308b624d218ccdeb035e3782126cf450a0607ea036c7e700d907be0f780651e0e3e5c45041ef905a049c199824d0fa60c0c1ab81cd09163d440f7413b905a0d5c12681cd0666104409d85591eb20c0c3e98db91fe2122c00781efa1ea3e1418c40ed8b4e22e2036c1ef00d9028e2d3804480db1dec052818100da167c3bd80a50666166421f8cbb0ba2028c04f85670fd2065c3f688af0f7e114407a87b71fbe07ec09580ec8b3f1dec052859f03030ccc0c0459f8ef601b445680a509fa166419987d30736167c7f785bb2151167e2e885cd0a9a15bc29985310a6a1a7c7ef812b08de1e0c2cf843917722cdc5db447f9b82034c68b439b832e41fc2a985ca80db029403690a883f32244584406d80da07be052815f018901b603680a506661dec1ad8377025a0bac2af85bb0b4e32ec45c90130ad61ffc2cf406d814a0ccc3bd806d030304b40fb406d814a0ccc3bd87d320fe346405282eb09e61dec19987d320fe0084276835b0cf616ac2d3812b024e18ac2ec82bb0ba211140c0848700da0fcc228889707362ff20c0c4f3014a0ccc3bd87d309da0d6c33d862b0b560aec2e884450b4e17640b1907f004211fc1da8181213243d418c81ef04061eb43f780d119e606ac67d418183f207f40c080ec91770ccc13f837691730d6c38b48b78cda19a426b90d0804300840288581071d18d62f38a648abf157c03381170c690ece1d9854f091503b618980ed17f90e1674683851d450e36227838c916b371c73d80d11a41022e0e7808a80b7016c02f906e916710dc59d48af876a01b2130c4a3094220643bc84868237046c130475b8eb61eb2456c7d1014922a605b8b0a913740640ff41bf9a2e39f40d68e4c82ab05548a681bf113522666978d9501ae3a32277c4ef1d2d1dee12980a485c722643bd82e2914f38dc45381bb034239aa453cea5034a395a451d0270909228612681cd066641d4677489f8c9e17421c1c4e5070640aa44dc1a71a0d22663bd8d0883f307fc29d81f8912f177418c4881803e026c0454867897a12ec58040a5814a22047bb878d0b2e32f464681f30bc2219c44b895711ba24f44a9845b125d225e343897b129223a467289388f1b1e343438685130122060528881111f25dc3428950814b0294433888e912b2e4c3408b908f6329143408a46889b055c2ec80450b563e52052c88f197a165c1a0844d014a223c65e8c7d09ae40cc2518597212a0d0427987b102d1224605b8a608f63412421285d90a7e3e8c03287b0911f0294443c775110d222e194832713a9221e5cd8681173921d6576868115d51dd6343868517d103ae3ba90bc814b13cc27681990c4208cc18780a5033221d427987f702d213b485f8199018a210c07584451ba121d643a88818b3a32f42f585a502ae011243cc2d710ef0d3443b48758d0a21d2052c0a502d120f6288883c814b0294605812b110d21d645585a704660d1c31081990b4a3ddc27690bf10ea3eac02285690bfa194a43aca6316962de443a8b0a90ef090c611902a90eb090c815831d216921ce2478b5a90df10e45c3484996be2d6c1c58b589087212451f43ed87da00e41fa47e789da42fa0bec24f039a0ce442181fb1972172c054817d0fcd21a62e785cd0aca0aea433ccbd02ae18c40b8486586920d2c48d486383a21622430c55b0a9e0fd242fc5d91f292176224848500d23f2a41ec6210ca615b441e485786920d2c56a4855886e276a428c4ed18ad213625e84bf13a920f622484ed0c42429c41e8f94909712fc25c89ce909302dc5714847891220f624281151fc120e681781fc89df378c22b8e848227044c2778fc30f52121a307c60f0ca520de5c8809313a520c601c8f38900b175424247e1859645923dfc805013e007a33fc1d103fd15ee0e687be81ef0cfc00f809b01ee052a075c6210d4615b407581270cb1089e16b82d1125905566908e57035239ea075c1590c4213b419f81351032) (ReplayFast.packedGroup 6 0xcc4502c2eb1e79222e4458e2b14092b4e12380e283373fc40cd855307e929be7f88a6f03352b3e8a5856e9597066c11747db81261f6a53ecf071f491f1e27187c685633fc41584a6f8aba122a39ec73d0fd928ce1e58eca942f041c4d581bd14273b8476584771c0526ae69e8cf108ee34b223fd10d08fe45a20c9cf8b032521be70084771d8d19a6437894c8cab3b0c23b8dfc85db0d6c0478c7b05da1fe42d385ab0b7a195402241ef884e19a40f78083010e151c0b1917d12e202b43b6897122fa0bac198835b03ee04ec30080c50f4e08dc65786951a8a063c519466983de19a40438083135618c403687d113e214b42cf49ab8fa218c445746698cd207bc041806d0fa218c40b1859f0f1b22b42728c5f0d921acc17b89f08ea308f43a8477b847a3eca334c1ef010e1f44528917d115d07be0a985711356020c33481ef0ef61a1434384270c621e3456541ef8cd226ac041877b00da18c40f7878d8a5a1e323bdc6310ef519a604386310cd126ae0a9857118de221a3d8c0b712ed19a63d886870d0a29ba2bec5690ca50a2e25e84bf1321053e1238d2481072b3c145808306b615f4145808306b6023c11b81630fa2021c3348a150026269c0a7892315aa2ffc36486b317f629e24d4c351020a38d2334c0830bfe2c2a145c28b0d0a2b8a2b8c2ef0b4a15c445585a701490a2e04384f302d2020c33a8b0a81571884599408396121a0404380ab0cd22c2c0b182eb22fa3dfc198813b0c6223340fb823716120a2c04189a915aa0d4408288351c6a2bec21b8924935325c443aca7d0c0240546924083810626aa334c2eb143a058c4c28631142e138c8be88ef142610dc3f6874d0d660bdc3c889fc8157021c43a80ab0cd22c247bf868715ce2b9441a813b15a521d63188668851712fc25c89a88157283c3438a1a810726a441a89a280770b8412d833d026a03e41b88e13051600ec04180aa8cd321d43438668923b210c48e4b1b935e0bdc540473d8e7a0bda2ebc5151fd5021e04385d702be2ca2542c09301222a124dfc9bd0d0226fa58cc2890a0e3462467c93508722cd2043c15f010d1d0605988c6810f1d0404348c7875a049c72c47418e82233c443408782be175c58c874102b2021c7bf8741110d021e0a984e309e6212c443833d010e0854301894f09ea1cf44634b198332057c31888868e6f10fc39b49f195761a0455e41ef83de2a920f4c23d03d11dd61698b1a8cd31a1458c45f989c62f821fdc1cf07f5021e19e80868baf17e42eb86871691175e2fc85d70d0e25d22ebc775119e1dd419e85f906d213cc0ac8087842a41240588367015a0cf409b81570c6216ac2eb8171010e19a46338b2f0b6e32ea468c4bf097227c23bac5f90ee91cb639684f48bf317e43ce8b588bf317e45ac85ff126917e65ac85f911a232044da48d196b217e41b4819902a6166c54384e3097e0bdc3598b3b0e9a10dc27a45f98d4217e417788d1016107a60e581e88c3b18748024b598e822d463428b4a969f0d345334b4da146414c2e54b3f8362369259bc259031e2ffc0828e4096572cac67f8e450362385a3bbc6e50eed2cc60038003023d2cbe2dc80b096572cac0d281bd1a1d2cae73b81a31a812c4e5898b2b0376068473a4b2b9c8606bc70a4b139d6238b40d28e5c96232c4458981af038a3432589ce75035a34fa588ceb11a4e06c472e4b0f9d2a34ba582c04307492b6e69b8edd036239ba562ca0902f2289a073c12b2142039a561c537218a1682560c54d0add27d62aa80449187135c63e4627884616bc2f8855d045d166e26d85950cce17ac10a83050b36055c1af8627008914064fa8f3e860f0c1c87f44c59b621992260cbeb085605bc33d449782ae412405885550b190a362c3858f033e130446040c382ae237c061426d898a096c280828d01de1784461413f8d66392c09f849704d926de84f8fb28c670da431947bf89ce2f7a319d10305ba2d4a17ac2f521dd11f623e8f69188517c60ab8423217e1284024425784ae3c0a1b1c157118a113438b85d90be23e62061c1570b1a030c2c78363033d18c631887be8277055c4db8fbf0c6604ea533c32114cd2ade24588190c7a19b2558cef5187d231622488c486c70d8c8064aa7888e1b12292c33d0a49187e2d784230c3e318a550cfd118bd2a4e1258c9488db133423647eb8fd62a3e3858a888b2715a42c985d095130d2c11f8c9494e717a448747e38fc61c32534c3630e6122960f382d70dc222924fbc9f7076d127e2d5849e94cf3fdc16b875e917707341ab82530666224c2cb8cbd094e22ec7ae40ed81da42a2532c0971b6e1d72429c34b05960964429855894a708ec19a4a1f8992456a4fbcf6513eb155c4efcf37045d15ee09a833f0af52756310876e93a72e3441a8b90939f15a402249c596861a1c59349b996b61a1c5b74895947a1a1c52b477b8ef622524dbc1570bfa237e28488de827718b41b1819f0275237e2d586648ea709442d787528e3b25ac5e68ab50e3a278a3edc94101222a4a3cec15718fa32f42ce879d0942237a2acc31f069633d2009cfbb0fb61564009469f8d3e27324d0c4370705260e4ba87bb1285260656e868115b5234e4698b0a92f72de43408b7692b308e47f6471b84721c6a48dc337217e128433847538a1e1d4c7c448e9943e261c3e28a408ce3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d405885a32092155430981b119021c042c8868708ea18dc2e98841197a040c58440898aaa13c409b815709ae125c2918b2f0b6e02245d145ef997a165c2e988b70c6d15d62c886870bde054c3f38b090bde054c7bb85910d0e1a9a28cc4ed02ae1e2c84a90d10a3215d47ca46a7863a29845bb82cb10ed17be34385911de606c413385ef0d4e1b7646f8b090b5e2ff42f884c515760d0c219873d13d51a9e0d885ef0186164434386a68aeb16e42ba46a79de629845ed8c5f09721b241c186b30fe23fdc68989ea8bdf164434385ef14c22ddc58486998d4e436a2f7c6870b22090c530833516ed16460d8828d02a6166c312879d09c2164482480b11902184c2d1810310ae2b5453c8af9134e0b2c3a3410389c6040c54a8b69138610dc39e410384860b2c23c87150e1a040c35983ad016619bc55681c7133116460d8828d02a618943ce84e10b22285456a87d514f116460d8828d02a6166c31284830f3a090c2c88a31152a14b45b4459189c60b2c19a84790fea294438984370e5906c60d888868a1b093c78944719dea1c2c203c31d05ae1b72161c6210cb106c60d8806d218618842af8227120a095413381de844f22ac2d385a509da15b42b482c3108d077e329905d0f5906c638281b1044e077c7aa8701033a2134416854716ba412430982810b221c042718471059a02c42d190490c260a04284850d0e0213d42198ae3139e063c34c8237118e1bec059840688e3142c284874b0e9a1bdc3598699134a2f0c0a191790a2211c20efc1df0e020674342822716f2412430987010d0a20b416b85ef1256063c3a087ea8bdf0b5c125875508f1089e2a3815903be089c2118613147e0aa45ae422782b2077c2a38b5d15c6306451f41df8a8e077c21186130bdd077e34281df14c506c638281b10a8e138c7aa87012092184c11347558e161bdc34c8b0a844f279441682270c0613d43a5874d0dee1acc89c8699138221cc4334699859a195a113c9e5105a1a1415384f50e9a1acc11389cb10ce123c5b842a791222f22113c25905ae1d2c3aa86f70d320a9c23c824b1255077e133868503be24ac4a58227166d077e0ef824b0669200e4a8838315c51c5e18e82d71889077e342831d10f22b720d8c54703621c0446a8423217e184c25481df0c0617be3428b7921b6298a0efc6fd04b20b34877911904b2138c8778a5909ea1d2c3a687551dea1b8437886990bde11e47e08a47140223d42f081de8dfb2d743428b788bdf2f3c12c8bff08f2291c51e8a011782290223cc31d0bdd06c62a38159036211e437e8a2d0c051bf61338603142e1a1438b447989c611e4401818f059a1bf472c86131f62065a0d8c159059206c43018a17145b1a144488b00942f180c342831d12ee21dc53141b182b2151c27181b108f2285c401c80310ce0e0c25d84bd16e1285e0c782c90dfa3064309911f1c9a049c7f8869090cf252c342893c900728b43428a388dfb138c59b865714b21cb437e41b182b2151c27181b108f3219c27a874b1dea11e439ccbff15a911e650e8685141d06c64018267024e04ac09681b1032e3fc482190b70aca285a0d8c0c5067e0b24271826709e606c422285bf0b8e449c0f88dab02960fcc25084b709b20eac33b84f50c261d2c37b873908f2111c32b8b72836339a46e88d2f042206c476b85bd1da5200e12a890509e6200c0968e8d1a2e11142b681b11d21264e7698e37037a34ba3f2c5b30afe1f92401c9051c9a065c401839a932328b44c38a4108b62912460c233061a2304182862111562adc40c85f50cd50afe12282bf02f20bf4195444d9f9e45e21bec32506f90a362d28233061a0c14460828d21fa113212ec9931fee2a7a11cc84b09c6261c12e84f4802f12a400b41e584720792381c9911832272a0f2c179039619741a78259059a0794330870298330b3459b4c1594561a045144c0f83960caa4e7c175139d2cde1a98b36939f17342e885a7139d20ee177883a840f2ffc0828133063a0cd41658259040d29ce2238a7298172b9455380828b1f2d743dd8b28898b0d840ab867d098a1994250858f0ccd2f8e27184f50e963bd45ff8b5c84bb1d2c3a68ef50d662ffc12e4bc1864a2f8a449c2c921e509961ad83371126165c65e84a1116e09925a7cb4f17811c5e16b8b4a8b633e4c2d887169813096c61a4bfd8682165c45b85f0908f188442388aa819312ec4f280c9228929961a682be86570cac5324bf986d2440a5bfcb7f12dd1eae8bf87aa8ee713343b947378b221cda5fac3371e791efe27287be91bf144c46f48c18c3623022a4c5090a912b460418ad083df099c0f743fb813e0fea103c34f040d0e0626c8380854b0c841524a2f868242124cbc4bf0976265a0efc17917be30bc51741018202446c0ef8d8e820338ec0808e9297d739840d78eba97c717a42c1817901d52f7e192817917bd232e46581e297bf0b3484d4bd1860a41e25e1c0831fee2b925d9d0cd227d262625f84bb1311189e28783090c4d097612e8b5a97430bc45d04ba398ce32ea21dcf4f08751a7e34f8b8a9743216c1404b978b2a125a5bfc43717812df62718b968aff20842bf4b5f96be27ca3d2c7a518192dae082894296cf10dc5284a7d86e229f4313419381f20cec09a825b06ba064c84b4b5f82c62e8a502c33d14092d662d785cc95cf) (ReplayFast.packedGroup 6 0x6c647e88ed11e623e41be88d682071f1c0d881030eda18043d38695030e0d4456b4103a28a040c42a837f1352268a1bfd1450705040e081837f05ee1aec77a873886ff29ec8858a708207317c7e88102836306c44b8428b804a058c1bf898b06fe2984072808906fe28c4145845b14ba0d8c52d428b86fe099c012808901ca0994145816322fa2624271832a86ff00940b1808901ca0a2c208837f072e279c3f389a6872f10441bf8267004a09941cb8be10fce2c221cbc02522fa0e5c359874d097e109c3f3836315aa116c581442789ca45f430084f488230dfc133802504ca104421389af1392108c4498bf4884f0cdc13387bb1346108c2f882510a9e1574873875a8823099c012826522fa12fc2088eeb0fb21aec77a8bff16ed104625f84e50f761f6c3ec86b30e9a13d421b8b6886ff00940b18267004a0dfc132c06d04c90dfe2728c5f0d921acc012917d06fe0e5c42a84110e8612dc1c144118eda1f7c4cd4397897e1f6421882f71fee1db41b18aae86ff0dfc42a839708761f7c4cf43978f76270a1bfc4e518be1b2435984bf0f4a1f642188ab50f761f6a145c0e5011223ec01281630516260c4b8426584ca1e42145c26706c61042072c0e5004a02247bb87c7018645f417281630f224514145832b91160c0c3ec898a86071acc3a68b6709e90a2e01283370fa608dc8be80c305ca058c8a2879112363ddc14589a710ea030c3128303086e0cac5408aa714f50cae8c382f686072bfc5538afa85170a2c3b686010d290a2e62f8ef50e961b2435991450206215427a4103864e123c3d28ff7155d03960128f7712e2022419b891b018618948be82e502c61f4c3c8823701ca24a44928aa711b1039647180e50206245c55389128207072c0bc832a81cb25ac55389668113040c2cf87050206167c012835b0112094417c83090c3d0226012835b0112097408187d101ca06c42a340e5920623cc47788ed11ae0ca4072425d86660dfa0d8c9231832250a081c02504ce022408181b103ca09742d782510ea63c1c0408b4d051627c40488386855342fc25584a1084618b42d788df02ea16247b1842f0a661992145c8a102f2091c70f425d804a022408181b103ca22bc7bb8547115a27c43d288d283cb0ccc3f441b18362040c0f284230fce184c2a382a912f5079601281b109ca040c04481e504ba151c85485a311a6317c1a980b70d9a1bb43bd89f084bb22b412e898117fe1eec36486b3163509763d289f083cb009406281b1020602242138253030222b40f289810f762c220f2c327097e139462f86c90d66050c0468ca68363040c4574113848236ba081c705004a15241ad81030b5e09441bc82f8820700941788103004a1e443e885470112044c53c8b0b15aa269c25e88bd17fd044e3e887c718be1b241a981330f22044c3d287030cba432412c89c28227306454a410381120a2c0128791020626144fe8a0d143a433404886c10d7e1b943798bdf0cc222fa081ca630652262c5038a3101cb04c40f2408982c60096081895104ce06c4081825d004a054c05890490aaa18ac0cf81f31902109421387010c8202040ab849706ce044c3018303109613d424c8b9b172a1b144e640259902125c058904909e611d401280c309ae2e5c61e8c7d015a0222012c7011902125c0128aeb18162692012cc8108ea1c0424b80b1209215541b38157004a03942ca88410ba618dc02290710a7e190404084c10566040454e40e588ea0e5a012cc81109611d4380849709c602c42d1904902ae13f41a08cbd0b2e180c2f784f5004a41c43a5874f0a7e02cc32086e90d623e7c11b82b3042e145c0724497851a1e74241859b072f180c4258b7d09ea0c0e3a686b30d3d09761818f77072e040c0d880c302a6237c12e88f512ae254c25c8aa711ba0d0c68985f10c06200a12ec3031eee0e5c08181b101861f1c46f8267092e16bc5fe85f1098a0d0c219884b09ea1d34359851904b9125e1818f77072e040c0d880c30f8e054c24b884b09e2148c5728aeb154e2692291cc5f07061b2430186b309fa2a7428cc2f7139913c61338a4511d2179c520449786063ddc08181b10186054c6898c8d0c0644dc40184f1141d0c0e08189510606040c24b81530fce2b8a278c4e3040a28f47388a01086e12ec19281cb012a1cf427a89870e9a14ac84a4303840a040c4218303072e06c424b8153084e13c468982150b2a0c140f98f3b1322168c62f83530d921b3435986ed0ef60972278c497084e054c1028103108603141cb81b10c060d8c89b838304ce26447388518892f099c08183971736163c51f4397820606c414684830c4a166c3018153226e2f8c51f41038d0e040c4ba84970e02040c491849703621e742cd87010c4a040c4328c811286238c488839712c9125e081868712ea040c0d8828d09c21e7431281531246250c47d8a531221040e34381b104ce16440818f770bf21b742ba81b11902040c83880b30b221a1c06188d11eee054c05885a30696090c291849709e22102291cc81197a13c62f089eb0f8a2f6a081c5750e0216443438b090b2206c42ba8c810d0e040c0a980b120921554315819f03e6234421284270e02190404080b302ae168c1b3834b0486125c089c841098205bc21f8c6d0225125e3f8843b01c61ab435786e90d661dec3ec899e8207)) (q (ReplayFast.packedGroup 6 0x20c064801314be0d2c2388c0c8193004c4b9408f82f22a5a043c0b708f9020e009816502c62e62036c0f7000a106201ac33f01363c3a00ac903002a2872012c8a9036100665858015816e298a009c015010e006434380350026138453040138032009400a80870d0e00d403680130106090c04785ff18de3dfc0f788950fea138c21b84f5230e1d340e386e1131e323484a8a0b0b020c7c5fb408f804a00540438a2280db23c42ff8900806b00643428015010e298a00cc087002a004c51f40158026005400c80350bfe01b421185b30c32023c21980c902ea1fdc34282a6819342fc25584230c3216bc17f87e4811f01b42118613002a424c00980350ae2054c2ff801301ca1bf2036c0190026023c03680c90d0a1fda064c06d011e00d400a85ff054d023e01a814d002613cc7cd801900da10e4012808320561b3437686cf0d9202dc1a98035002a17fc099814d018a023c3428abd177232645bc8c3b0721023e21c82ef0bfe004c54e8669173a08f40e5832d19321974109868d16ba0a646e4406d804a020c01a8015003215042ff806d022202341c184b7127e27ca036c019006a00542a085ff16be0e0a01ac019002a009401a84e10906166c04188b3070612ec25c8b3c806b00945a88013004a2ca200cc01305da00542ff888e802b00940478157002a31f465e859709fa128425b90bf0106006401a81710b5619dc2a785c908660e0a01ac9a104c90066012808f002a31f425090bf01060d4c25b801300da054c2cb8cbd02ae053c09d8171036a16ac08286771c6a153c21985c8802b023c00981d7019231bc00a86030d0e1fc200ac1e9217e128404780c9067a19b421181570bfa153c3f3813b187a075c7bf8c6f0c260d940a6801901f20dc453e801501fa1d242e28f97084200d44c940198026054c8a2823901ca00643438a908473004c0a9914509ca0534009873d00321a1c11c40c983ae004c0f487e702a642fc25084230c26023c0128257116603241a1867101ca2c7212bc25703ae004c0f487e702a616bc04780251a260aac17b86bb1dea2ffc1758433098a2c72175c08f1a260aac12b81d709ca1cf2155c013004a0aaa0ebc01303d21f9c0a984230c26023c0a78c6f1efe04ec0da8351020a075c7d38b7e83af06d4082835103ad07a60478013004a020c0f4902b0d921b841758c6f1efe04ec0f7830301f242541b88581011a0cac21b89b913a61a1c8608ab486571f7c0888aa5153e20d45484303a0561b24359801306fe10dc4dc871d0d0e274a175c025010607a481586c90d66023c00982570a5a0bdc1328d13055726c434389bc84cb004c01289c484af004c0128a830d0e2a320f4c0250106023c009814f1efe04ec0f781b517fe1b2437081e901f242541b88581011a095c4ab883512a5095e34390c1122d07a604780250106053c637813b03de3dfc1cb41d7829e3dfc8a88e34836b004c4a486871279053e0098025125e1a1c49c40c9802645ea047c013110d006627284f501ca1d344e487cd1531004e0b18087002645f400c8025011e18c47bf813b119a0bac50281d703de020c11b8257228a1f1c064898b06062eca064c7a510aa0dfa047c013010e009404780c913fe1e7413240c9811e004c01280c90106108c2d7825117ea22ec3138b4d025a31547de40c9802645f400c8025116640ac77a874b09ca0e0c3f680c9132d023e04380251446004c8be8019004a22cc047814f01061f9c5a2414f847a02dc2968d251365023e009917d00320094459808f0106094431380b3029e26d2047c7a50a5a26ca009c019010e0d6c01281b50fa20bc412e854706f61fcc04785410106004c11b81e904af281c81580b70d9a1b2c37686f9152a041415541e993e6009404183310a8e006404381cb0726298c4c58a310cba0cb409882f703d20d3c35d86bf14b6198437f8735088e0cac12b845c8727072c81580b70f4a1b34376844b13850dee0da835b04ba00945438025010e288c01281b506f6020c3e8854700321e944da41b58032021c01281b505d62b9c3c880830f1a22ba0dac019010e00944df8c15036a0e4c11282530106031405b82411b810e4e0128896836b00940438c1501220bdc35d86c11dea1ac481580830fce151c5ff81b516421a0459141b584a216bc04380250fa61d4c1848bd101660aa44598ad28033006404383ad12e206d42418392836b00641d681b512e109960f28264875b00943188934836b00648be81b5010e0094176813b140a020c47d839786a60e5c5bf844712ea1e844a1439791ca2dac71a42ed804a24d20dac0251efe24d200cc59f0fa2151c043835b04ba00940da890711da1fcc17685410106004c309891306a600644844087804a1c0404341b58b3e1f442a381b507271c1447d83930d961a4c012893505da184c4a1810510fa25ba1c9cbff128600948498013126906d617887d111ca009434d8541174224b446d88f106a22ffc08286c90d661d7449981b5119e38d20dac43f03690df61658478865712fc866809112b21b02145c61120aa052a0dac56d07261b4459941b18f6224aa0bbc3ad024e196a081c4d9096503961a881050db6124c71a4089864e099c0bb8dab23261132012c08902be0092044c02501120cdc8be80e505161f4487184e10f3a06d43e382f9046e040c0d891450655) (ReplayFast.packedGroup 6 0x4c57442b780262c52145c01314d9089e0098bbe83d7004c5da41e980262eb20efc01312c105660098af48297004c5554135826a38a20a3c1bb035e385a09cce771c8a068475941359d4e069472c410d8c16177a07dc0a90ed102e611688210461020e7288d1b035a3a02035c3050ed5019e096865a8017020c26e8165009a1cec005803509da188486182270cf619640358305025a0a2c03382551c41020e005804d0e76140c009816512e6004c05c808302ca00d407d8aa3165a2e7c5c48ba7171e17a404a85830f921c2420740fb8026013439d8035001605940ac8083017204d440d844518b213b431090c31156089c42386530cb201ac2d184a3095e0b2409681e90fde00c452740b982ca002c01a804d0e7615b431090c310a21694351806b1e6609540ef4083809a1cec146800a8093012451285e3145501262f2863480170594005804d0e763ddc1794031961e00c476983d11d7500c61ea915c8017004c026873b028e00c40058013006a013439d87e7009232443c280b8801700c40098035009a1cec3f3800b19221e14086404989da04d430584d901f6112415b84630a7a032c09c400b89da04d430584d901f6112415b83810732002c23180cb1f2a40d40a54031806204a4024403180620484024c04d01061cea018d0950b0e1e2c29b834309be013439d8135025e03ec868860d0092113c0f5803081070dc427687dd01050a660698dba84cb004c5518179165901ae035825b8026309a12bc0131589091614a89de842f004c870414f80262a8c1238954828f3ddc83e410d814202e648282551d0502860098633174a0b6c596409b916a035406e8ce280d7004c4aa89150476249a030c013171225841218af480b3004c5c48b3905b22ef201ac163009a1cec05c833f02ca05640358217039a00d427f8679049e213c0fd80a1028e3e5c032805900c2202c04d4035842e01ac1278159009a1cec086833f1e0e3d447cb814f0069085e03581590189043608a8065091502ae59586610839026e222889e80db092c07e406b8156013439d80b9067e13b4310806b00da0484086809b0296128c24285a51e7d01ae009804d0e7602e4035862109da02ac646815902ca04d408a848b03d62064244805f0bba15ec0648227115619ec16186530b460d1c1648c050fde3f8c22280fd03d2293c0398b0e83d3004c088832306da1c2c3748b0716ea330c05b821680d71884276811708e6347c035806c8363049c59940ab809a1cec05c84ed0c421a8c0368127015501b624481eb1032114403641939802011205cc1650171054674886471cf903e600987888173004c64680fd184a0442026c163002601340b280b902b2004c026816511fe00ec07c8193128e0414273895518b207a448a81b12226054477a870b048a32520f4c03b11aa03e20d8c04d0cea03e600980f9009a05940f481d681f3013407c865f02b20dc413281b104b60b8430241b1802601340b28159054e099c0d8825684cb01340b282a704ce00ec09a8f0103620a62026c165009908e63218ee0809b07bc0b1803b009a08e4009870114bd08e600984231f9a184c8788b74809b0134849803a82e3004c5ba404d802603f4612804c81d70ca4263858318220c04075414fa0e61fea088c01317cd0136009804d007604440a78c890026424c34c8b82829f138401d4111802613845d3410380262f92041c4df026a1e2c84a90d10836053a026c15902e20134009808304ca004c83e803b047231640818a090492344c52a9095012a1604452410380260d0c2f884230f16425428a85090c2618342c090f102062a5c04681108107004c0418be684cb2e0c53687bb17e508e60098b61174a1eec521404d867e00ec09a804c82e3004c47f897f12fa020c3dd894681070d0c26f867100770594009808302e2058c0ac8013010607bc05c8013010600ec11c81ef04ca251c00988ff12aa0c8c155cbff1dea2a3a132c67503ad08e6382803a840f004c05c80c883af004c3c7403b8026020c01d817195a202e4493403b82b2020c01d817102c6004c10381630026075c11c8265054f004c05c4299802609964bf82579efe25e211cc01316a624dc58f8a2720fa185417a80f682e3058c00981710106081e04381e98f2e06d60098792810f004c816403b810600ec0da801316a624dc58f8087144d00ee01d808302e207a40b181d683d3197c22a813503d20cec07c825b1c260b8488a8c9d0a363dbc4154171810607bc00981711a261e3a0f7c013168d00ee041803b0362004c32f845506c207bc0f48163165907be19f80f904b60b8484b911505824484652902083d3004c60941d78026255405c8b2c8077020c01d81b1836206d600980b911fe25f441a89468363004c5a98b1f106a289a01dc013010606c47c6803a8363004c6468b5482e3004c01dc03b0f1d020e0ac8082829f3e040cf408382ca020c072c01314bd020e0b28013160e020c0a780e506520b5c07b414f8106053c07281650026249c32e82070e0a251a0a7c1650026020c072814f0d0629aa0a7c0e50106053c00983290d062c545fc80f6829f004c282408f8026023a07ec013173103960b2801301fa03940418b17191e344c84a8c8d15fa160453f80950223092445240fd802603940b2892681cb059407240f784860d2c6118c0c81cb))) (q (q (ReplayFast.packedGroup 6 0x1174211809301e602dc6a98f9d1b4106560c78ddf09e2063c63585190126123c6b686bb1ea63e748048075016e10820a7c14f0482061625c82b70bde2b420a7c24105d500f6064811104b60a9c00e8035011e00f411b84d9039a28ba047c08f07260c84196408f863a0c9c19d403d8192044412d82a7003a00d401e849708220cc41cb834914ce230c238403d8192096c08882a7003a00d401e849907260cb40e386bd07f500f6064811104b600741538035007a093c0a7808f05fd053e249850509721acc3868716811f123c359870d07f603f201ec0c90222096c153852b003a00d42cb803d03fa1ff46bd8dab2086023c7408e790816177a047c597068207fc0e881fd1b561ff4179859d197a441c3208f610ca217ac65d85cb008a11142ab83f2807b14ac2cb8341015200f421681fb032a073c1118e21197a407c6b8403d868200f4883401d854e00740dc800b0a56053c10b808f015a09a417e83870a0e414c0c290f885fb0d1c1bf8351183626620dcc371054e00740b18269015a0cdc873838703dd007615382fb003a02fe6398254811f0e5c0208398803b0a9c17d833704a213fc8738f7b02be0dd41b7808f032a065c006800f0a2a144c00e408f84d202b411b808f1abe063c2598497181e0dfa047c257016e023c0c78d6f1a8a06e40dd82d5017e334c6ba85170ada19ca17dc1630015023e047849884b70444064917d09760324088825b22fa05a212dc59b22fa0a9c00584db0e0231f412d4217842e0cec193839284b745f4050825b054e2e5c0589049042a21042ee90d10b46174c18d85e109ea0db431b870d084a1acc059844d0cde0dfc1cc899919ca0d0a17ac20f01c90a2e0a9804d02d109f620d83930676442c22a41d783ae0e0213cc15f051508ae035822a84ef164c1168868829f092c0a742698be20c0c1a8420f816e0b0a09fc131063a024409f41e7854e10c41c941e3849e3cba0ecc2a70bb90516005816881d744c42c785a51a590256153800b18e50106107800b00820e4c1969143069a0d2c210870115a10106075800b028a0afc0bc8249008230bc0f184dc8083002c1078145057e05e419286e30dc20104379870d065602540f38276812b05e41ff81d9015a025413440eb8016083c0a282bf02f2092419280eb09ba078c37186e10de61c3413c81e785f61c82020c00b07fe0764056809502f207640208d6683c7002c1078145057e05e4124832507fe0764056809503ce078c2c082fd0602101c38686f104ee1d94134832b09ae43aa134c4571ace1d5c6c6414580160cec0a2914f0dcd05160ec800b029e099404a820f067613240a280f308aa0c940f381e3185e1604180841909ae0c948758279229e1bd20a2c32505ea0512107c09507fe076416480a1054e002c29580ad0bf20c942fe8265029e0cec26484f30bfe05146a886c10d7e1b943798269185e09f420c85e1041e1154620868b081e0e2c6b245ff8142025413980f31ad611542fb84190eee30ba279c75720aa4174283905308de13cc07984548bfb0b5c2fcc2a703dd12ee153800a860717e425d8097060517e604a809106610fc60ec85f907e202444eb4417882e209402191828bf317c41f841db9d22076c74545f1812602544cc444d95a20bac7fb844c8bdf116c22645dd87260cec249845508b60eb2282c5dd0965050619081c7028213c61cb80f308e1136628284d9047e13c22efc41105da321c24b41f5807207d22eec1c7092d16ce32b870f0e2d16ae2d58ce91b6a068c6d645ab8b56337c0d28cdc8b5706f459f45a5879234d22cfc6c710fd164671b916f1a62341a2c7c3d51465162672f81a502711166182899c862f0c5c22c4587908e160e251901087f70d245494023804604844194119852a3cfc1db83fb0006046201fc03f0ef9011e0238d168af7345c74583cd1d2115d688b88388a3f0584476451788fa0b341c144ff84a20b0a279cd591aaa071466742f58d821afc37286f3119506d61a980b7136e303207ccda906ea369a050c1b501420a9c09d80f8836b145c0da851709e6145c15382f489e70b4c15384f285830b040c7849287d313fc40482ba84bf097c1778c4c86230fa401c83a683e7112426884e9062207cc46284b50aee032c2ec851f0ede155c80140138026330a2a0c0130f0914b6009877e8a57004c7e64523802620fa28cc01321d9145e009907c8a0b004c7f144f58026313a279c013128d13c6009892689cb004c50c44e380262c5a270c01317e5137e0098bd489bb004c4fd44d98026255225fc013178912f60098bd28977004c4b444b980262b62259c013138d12660098b1e892f004c5b6449380262d8223ec013170111ce0098bba88e3004c5e5445d80262dea22ac013173d11360098b0c8897004c5f6443980262fba21bc01317e110be0098a4e884f004c4c64423802628d2210c013144d106e0098a428833004c5d3441180262e3a207c01317110eb60098ba48733004c545439780262d021c9c01316590e0e0098b528703004c5aa437f80262a5a1bdc01315910dc60098ab886a3004c559434780262a8a1a1c013157d0cfe0098ac68677004c4e8433180262782196c01313750cae00989ee863f004c4fc43038026239a17fc01313d10bde0098bd885eb004c4be42ed80262bf2175c01313590b0e0098b068583) (ReplayFast.packedGroup 6 0x15c43e8800a83d3130c265832a83c33f2c22488a283bf19b41b9866683bb054c858854683b7186c404410d802605a204dc09b116a0a64688409d813a04320e7c24704962a6a0dcc1f912e900c601883f700b106d67a2902f0826332a0cac111030b040c34180fc829f0e340ba40eb87ea03ac02c414ba2d60162089c38b00b101862cc8441091901660308059170d01860b381ea80b301648148059032a01845db811302961a0c4b1414b8296044c48f834b00b2256c09e8061176e0da42689083121a07cc11d87330b020b64336833d1261044e0898b65029e06140308bb70d062ee20c2c0592106024c09e805909d60d8446481c30cf9053e0898b65027a01845db805909d60d8433e86831762420c46481e90385044e1908061176e0d24169811304860db438686b3038e053c3418bb0829f0c841a48061176e0b4c089824306da1c3435981c700b204f40a5865f210623240c281e9038602c4524411380c22edc169814b00b22bbc0e386b30d061c3457b9025029d0186030805902960584089419f89d6161a0acc58b0b4e17320a5d10f00b101860b2805983be0a9c1b4800b0a5a077c4ec8059049201841138009003a2edc06182a508e501864ec81df00b209242968bfb0d061acc5db870d06fa2d94030834b21260562030c1df00b2092429689d917f61acc386837d16ca1a0c5db84cb0cba0244390826b2126072c0ac4059833e089c0a589d9036a0da40dc8061068214b418e81df054e002463e821500b212dc26b875f028106e60ef82a704f5067e0cf81b586960d340ac8701085d067e4ec8683176e052c0cf870516c9067e2968683176e0c740ef83690596067c0a988d502b2018407b836d085e1c2c82486f70c26195a0cfc52d0fc211cc3418503176d008e011863b0471008e76f863f1dcd006e004860e802f13a400d40098cbe189400e84d103ba008c00485650c9e3f14713866b0b82067c00b84fa821b236c2f889b2813b2a1430b40098cbe189400e8009036a2752004c65f0c4a00742cd908302ca02b4011812705e207740b0909102a600244ec8b6503d206e40828d5c8013197c312801d09a2008c178859b21060594056810d025604b40ee8161013a1eac2fb8995206200242378305061217148358f390af6000c7838db912090276268809d006245ac27b83b70a2a144c10b410d8616009c336409d8742445c08640238b36077432f8625003a05848419091036a059c0b2825d0ad2414c0568023013a21c42e085c703f60e841cd8263120a031412d81cf1d0e3a247248e1b1b7a07848b941cf839e17c41c5896e839f24140ed409d8b36197c312801d02ca420c056825d0aca15a40b381dd09a2058484881b50a5213ec3d58153076e12ac1d08269033e170c2f5809d0cd6184c182830918c6031448281cf025235ec12d84ef044909a62688e270cda17ac18488148047197c312801d03ba059401142638cbe189400e90830b8e07ec4828d7a84bb196c32c85f504b908961128883128a436c4a9425d82ae0d7a12dc88b117223e20eec65f0c4a077400e42258be227740488aae842f0ee4006800f0f8507ee32f8625003a13440da85c10aca171c336830506f107ce4ec894d121a256c0b9891e83b72e2c59d8b4f13b506d632f81b50c4a00720dac1b5119106e60dc8a48839f02b40238cbb13b223dc4ad890d126229944a641b9944228ec15f8a02836b16dc84a865f039e007422090830886070c0f49031036a17d41d08799037216ec2df81db051a402a0e7c1b50bea06e42db9095206216ec2df82e7039e1104841844303860e840f481f303b724140ed41f38c12402a0f4c3f10d49073e2df82e7036a17842db909520621a842dd82e90cb218a40a981ef05fe1f1417b41c984d202b46bd41b58b6e197c713801d05d231040da41b98bea1ed20dac8411c4e11120cac16513b10616190836903d22ebc5d88aef048602dc27590831552072c0c08b651eee1b1c0a985a3036906061a682d31562300a089c9d900462ee4525902912ba2eac7b58b651f921aec3598af11dea1c341218c0d06fa151c2b88b348047276484880af1ed62d940b08023221e2b7c5668a11123e044c124814fa10629d2089c0af15be0df419a870d02a61acc0f98ff715e5008e0b09091015e3dac5b2828d0906054c0118b251476442c5ca4023a106424459a802304863212011c161015e3dac5b282cb08f21c343598ff7022623dc4af83350046054a089cf6b16ca0b2c23c870d0d663fdc3858ef5069e0584057813f029e0cd405b811302a5053e526908d1405044e83b88c0821b17d471340ed874a353c1d14089818e14f40b7846307f20e9201ac3370fa5004e064833304a61f4c00e865f02be00d415384cb002604341ad81f7044a060417c82c905ea031456884e5030a0adc65782590f7601d41018547011214c4076410d8666094c3e982250971004e102833304a61f4c0af835b05ea031465781710026044a01ac0c9054e00d417f40f396922f6c2f48be8807b045c31782631f96043200ec1110192096c153801d0682165c01a803d04a6227445d918502be28bc1cd81c9061e09741bb812b025a053c0798195064e061424c83970842063c04980b71ada3e746d7419589660bac78a842681e7053c07984b305d6063c72640f3829e06140ca8499092e)) (q (ReplayFast.packedGroup 6 0x19421f80f902c60722044c4430112110c21f84bf0886032404a809305fd02961a38041082102562218065087e10cc04a82ff01fa081c06480a50d62038c05982f5019a035c38686b303ce12fa06bc40703dd033683884f4814b1b0438881e7072e07ec176409588860254064408989760322040c2bb0325019622183250191018e231911c80a321bc76d4037857a29ba019c3df0b7608ba015c3290056092c1208ae28057443c19240218056035406d80330042099c7848d4c805700cc015802104ce08dc7848314806700ac01082371132037406d8cd8805700cc1338325065200840158237088200dc2dd85c100a2018c61080c5200e34a469b840b039e01ac286406399b2014606b8c211b1a0f7c031403780560194028803680cb00ac0328ff12291019601b8d29047234b2031c23b1b21014606b82771b1900de6cb80d71a6900ce1948033064a099c784812d065200840158051046e00dc2db85c100c6019460e828880c71704784912b1ad21e8c19f824c806f0c94841844104ce3c24096823703fa44ac01b8d6900f601a4007833f09ee13e4094824d03fa086c19c81ff062607441478317042617542298565014900ae015803300c6110411b81fd1e723c1c65340658ff60c140f1402b846e00ac01981fd00c711047a2405180c60084610806500a20ca41928d69195221ac2ae8f19024a054c50981b7020d0196192844100c60084192832902ca099c11b8065019a0cfc117806903850196010832900c901a63d181cd04550196125832502ca35345c58093139901460318021064a0ca413382371fe2014419f80650892403c8af820280cb0c94194802100c601444828267067e3fc4266823708d611a481e81fd0b8204a410140519fe2133411b80510a0227dc117800d00d213a4224882510ba4364044903d07620ff420a81fd04f1018e1928267221e0312019c24b048e2a72010c32502ca099c01086d70042099c7838325088200ca030c64d05e500ce010832502ca020411b9199046e0c94010832902ca02041338f9700ca00cc0758061099e13ec25684fd018a018c11485b50a9a16a424682250ad2451c2f68c710ee636ac1258783059a33f2030c59900c217342998ac0806700cc3394021864a059411b8021025a00cc03d80a900ba110419d80d507090cee02e8db3034e3722126cdcd1b9e08e46e9402186760c94194816504ce008405484412219008619f80d1046e14048868441004202b40e6824d1b720c146948d2d047234d42dd85c102fa407219fc24b10850cee192816519ce03746e8844101520cce19983379b9a09dc11d8dd30da6373a199c3e50e8a142479f8dd304ba373a126c1cd083e093405483051b710cb66cb8d8d04723642194c167064b01b4009824706e10c7e1cc834306f629cc4cc42e5809a1cea16dca690b4e1b1a166c661173909e6887890484cf0584125815f01f9095e2748cca84a7160c2c242198ba6081c3064213993a145456741a3955a063e1b48683031e137c00e8207191a3ddc06183970662054c5538470831f420c3418bc88307110c29440f981f205e60b380c881f3059c06fc4ff01be072c12b40df83ae099c17d825104a6037c0d181d704ce063c0af818309fe05e413c82e506aa0ca432e823704ae08642138353016e3ddc06287bf01f2317c16d8c170c460c7a0c7c1790346075c194826709fe037c129825102be084c0c1837506de0c94166818f195e3832192c4b304320dfa0c1d0610a0e428c0c1905d087e190403982f519d509e613382fb0a3105e60eb817904af094c1b8421981221c6c4068bfa83af081c0f741a381be45f40eb825301be45f41bd832502f213fc13381a30e361b9c36186df1dea084c26e8e4b0922317c13c421384ce0bea0d1c09105f6137206fc15f02ce094c199816301be17c40568251018a0bd46a182f5018a02b410390510a0e0dd46a28ccd035a352206fc16704a60ccc0b1823709fe0a9c12b8353016e037c0d18371039605e4109832d22661baa06fc4ff04a60a9c12b80b702c60ccc2f8823701be1ab41b7821903960dc2199c167097d0cae32d8659061e173a193c683067d0c760828c6515110c6e7d09010862316a42d6822d0a2215f2187c5d313e90c0e01c80ec86031b1c61e42fda21e2c2a17cc9eb0d0627b2175c22f12090afe01c82bf07450b9e7688ed904663b0215fc4cd1e350ade32a8eb4854b1a0c23e42998782158a146c3c1075d01661eb805884ef0f4c02c407380e60162038c07100b109ae21a805884d30f4402c4263879e016212ec3cd00b109261e58058847f0f2402c423b878e016211cc3c500b108ce1e18058844f0f5402c4225849e09da0f3c1c703cd085e81c8574842b42ec2cf41fb847e1c5a01dc205007507ce299831083d71494103419f84920a920ccd00f22be00c2057c5331609022626684e90f7a11248c1855b08d63cfc0018088808f054c0578546804b01640238f5b0af5005601280148037006c0f58237033208cc1878305218627542b887d10c42067c2dd85b70ca63d7448241b181523f8200dc19913aa13b40d884fb0b76188432c81270ae2140c0cc86210ca613b40d884fb218627547b581db0916006c79288170b7e14fc71041eb83321cfc0d8c19913aa13b431084a31032121403481b11fc106660cc87d102d2) (ReplayFast.packedGroup 6 0x25e48b8097018f1a0c48c40ab82c2032204bc097120e245c19e80c909a23dfc489815702762044484883511d9025e48b80c905b2059404b89090c2a0964877851e812f266448b8683154e2464061891280e725b447580971231013612082fe807700ec887820700e6007432f8065009a036c26a80c90b5e0d940a6843305f60bfc0b4825100263db43fc84a901560c240fb8f0b01cd02ae8878325003a143c05980aa80e700ec88780db0b5e053410382fb029209443e9830917a20aa200cc01903f100ee01d816500e502de341896c80e70364070815309ce00ec03280c7088210cc071834d016e01cc57c40b7886600ec22080d9018e03840a980e309d602dc4d38093038e1aec77a8bff15aa3dac3638b090386420c3418b0a816f0d342738065086601ce05b824300e5038e0a68ae310862e2c4e68c0d09921b243a886b3153a3f248418b9c81c3031c06c814d0076031422080650866006c7bb80e315c6210c5c589cd012613243a88a9d21062e747e487610d761b0411b8ef50d621cac62f80e1093601bc2068389066e02a465340e38232038c4d38ad51612071c16986b30d061c345859025210629e2071c0b704861ecc4e189eb01c617c484182f881c7090c05b834d0266061c071849d0d2e1a0c1c889ed2106266208ccb6913b62be45e38321016e090c0c081cb0345031e06c8951124600ec27580c70b4619dc363867d060a11044b281632106184c0a6817311d6005408c894a82e7248c01d84eb018e168c363894306460364082801b0556054a0b1c0d912a2248c4718163122211ec4bb416380761344336858102e6244208cc3210fd5031e06c803b09d6110408c8f6b0d8e2594063908312a205064ba868312ed031e47180c70385046601d844111c603640998965023202b406381c31852248c4a88943122211ec429817312ee07ec49a4119924600ec841835312ee25444a1832f0232054c09fc4e70639046600d81058d0625d206cc1670075031e04b89108077032419280c9054e0bec064843305fe1d8c009820f007602ae7828370807703241078065009a10cc00e80c31eee0dec27184370f7e08f41a9803b03260bfa04ac2a50925023e272810d0971022619c86ef03fe172c189856510b230da01ac0df0069021e063804d00ca032408c865f010e023c07c820705ca0c94009808905fe150430580ab1d1e42fc2d7883d094212ac2e685cf0b020a0c04a808d01b210a435a8d1c809b032406381190cbe013407c8325054e15042f940c7810e023c145404d81920c9404782070232197c0438547009a0b9438282ff018e075c19a8a7308b9031e52d8a730841013638281190cbe021c2a3808f018e124c026827c818f046432f80870a8e023c07c8549076e039417b81ef02e217a40828e971bf22cc4063812501b9046609f801d023232340cf81488233007408c813f03ca106209fc01d0e0a04fc00e8119010e050421c85470832138422380f905be148c1c0890f02c60bfa0a0c0c9040e13140a081770b2a16e401a80a482ef174484a80df029105062de85b5212a00d40a4413f803a036c088917d1a26052208cc01d010e0da40a4804d02a5021e0438f770039021e103865f010e006c27690bf01f2182c2a0808f01570324062832505ea3712043cf7700360bec17f80870bba02ac34187e108f904360af815b029102ae341844a811f081c064815f0016023c17f8149003600740ec868308fa112c3f08382811f057c103800b029214ac0af82070016052400e82ff011e115424991650725023e0af820702a60324192800b0292007438081e90cbe023c17f84f506da1c343598141089a2fec34e808d063e004c09e810d0b3202ac08c842a815704f409f801d0cbe08140ce82070b3236ac0fe8dc3209208641ca853d073e09e40bb8673015509e62958278843314ac00e865f0502086413cc54105e605762c48e2e8233081408680b1209215541b3859900ca16ec2df811903fa40bc26c80d682b70574103815b0015099e209804308ca451a123c4cf1fa909060b2820705f5063e5eb818f172508ae6918e9f04763a8200cc0190d06210a114cec11da208ec69d42139d6e34bc11d8ec681bb037474541b7960a119428481b7001a3cfa101cd3704923b320fdc5811e41079e76e8ecd04ba34da0f1c4e91fe222242c241d19a6e073e75e82771db9072669b8ebd04763b320e2c2691d7906de285839d07f906567428e8d04d2345a0a4c041027f032403681490142081c17f80fd18e606541618371027e07ba0cac14909fa06520cfc0f9006901ce03986a8832702440c3413f8ab204fc38641859542433206ecd1704763a1206bce911d0a08e474540cd82be004c103808905e2035c0668573061201cc06e8cd50aca15a40928f091fce02e44368db881bb35f46bb81c5163206ec66a8d691c3d022600480650ada02248c087950b9e21ec39b830e81b7019422240d785ea40fa066c35906ae0bd406283251a8d010625f8095040e023c02082ff01fa032424786b30e1a0fec0b840418e0a025410380c903de0614066804101fa0bfc1b88111038e09ec35982c30e1a07ea066c01d08220cc426f84bd019a067c0618470819b10440d184bc812b03e4064832500260722044c0650ada0bc48c085d110f60cac42d8ac280cb022422180130192)))) (q (q (q (ReplayFast.packedGroup 6 0x7ec7bb80431fe214d42a8810b02b60394031803d22ce191433e81b9052a16f403a40638216037c253815b0a6a14c4299801d0256393c149867d0b7a09fc06140438086018c22f81270395018e0218091003a042c0b380df02e2072c2528485024e1ffc2ec828f104d010e09081ca806f042c0fc402782161de404c401d8036042c021801d024a005c09e8719025200dc08e8167004e039c2c08241026e0a44039806300da03cc5a18b571f6e26f2036cb4b0d0601b2039c16701ce007409480430e32009c01b811d024a005c09b81cb0ab6170c7bb8291195201cc07980d880e701cc2f280d880e701cc75685e717b9010e00e8125008601e61dd81ca80e701cc5c282d916c501ce16782cb175101b6593882f1f6e26c2031c93912761a0c4974043803a04a401b811d004e031c0398079008604940b3810b027a005c43d814f008a168403185db195201b419c911480db01b4144414f803a009c021853b1eee32a414441378a6e3c8a063c65b0a6e031a08ec449032501ce00e81250216098406f4043803a049400b801d024a156c0e54037803a042c01c8539026e037a00ec01d006e02441004037803a009c08580430b860f6c09e809102e2067c2429037022a045c01b915280870074013810b0122037c0b8813d008640dc097811703c6368a00ec02701ce042c01885c3012205c409e801d10a215b40ca81e30056011c01e836b12a6044c682403d9d463a7c1348d22803b007401885c3007a00ac0ca403d806209040728027003a00f42e1856707de0aec0318ff1005606fa01ec10b006204f42e1803c803b042c018813d0b6a170c297816701ce090442f81590039018e08b862f002d009e07280e70482042c096812702ce07fc0f7820f004e14bc2e1817303ee0aec01e801d803a24140568d7b087601cc3418950807b02b465d815b0189009e096812703fe07bc085803101d60ed4013811d02ea29dc0a74027825a049c0ff81ef006214e4075820f02ce04ac07280e70482042c01e82e11fe208640568cb30b421d5c013863d0aee15e4031814505260ea4783823504aa21ea10cc1f7057500f6096812703fe07bc0188539041e059c073824102160bcc01e82bb008a02b41a28579004e0ab400b420f825a049c0ff81ef0216075417482ef0ada0fa485182079fe2449a0d2ccdb19a2069466941ff825a07fc04880310403042c09e911683ff049c2978767002d07ee76c8d3b04d23b020fcc0a101bd07de085913483df0ecc798404380863d1a0f6cea11d4608cc74f41eb9d163a341198e8481b7036c75b8eb5047e3aea06dc0db1d8e08e476940db8466098c765400b81b6002a0f4c24700150796790800a83c7078c00541d98606002a0ebd18f0015072e129800a83870b6c00541838306002a0d1c31b0015067e2c2800a833b0afc00541939c3a002a0c5c2570015061e17e800a83031e0400541799be2002a0bbc46d001505ce1ec800a82e3160c00540ed81da002a0b4c4170015005e00b800a82cf14a40054165893e002a0b1c76f001505863cf800a82bf4044005415d8402002a0add10f00150536814800a82973c6400541499192002a0a3c1c3001505168c1800a827f1234005413d8e5e002a09dc731001504e6841800a826f3e8400541119f72002a086c4950015042e274800a8207133400540fd89d6002a073c167001503960b0800a81c7110400540df89f6002a066c4f90015032627b800a817f134c00540a589a2002a050c4cf0015025674282771a2d024628e800a811f1544122408780161334403404da08e002a01ac3f3029500761b285b0802739f40d08e4c80170324009800b0099004e00e80350221002e00983710122002c04a80e500760a9c0f7808f0206021c06f85e5050616045ac408f810e023c8498170811f002c04a808706ae004c06f8297011e013409e80911e160c9418480cd22da3e5c6dc409582be002a043c00b010e057c072408f80260dc2043c14d018a002c06f820f064a370201ac0350015004e009800a80db41cc3db85d080830194290400b854e002c036808f01420514086801d0e021a0c04a904905860e0c30985b28017021c036800b014a01042cc808f01420bcc1c98493075a00742f2886318ba0b0c1608169026e4124058819d06ce038c87a85551e1a397c0f682b3098102960058148810f002c17f808f0142021c0b4810d003a0c9c3dc8094810f002c036808704ca02940c580bf1c3d023e07e80870d36023c1538087003a00ac295832306da1c3435980e702b60a0417f85fb038e3bf4077846f073a12fa073c0090036151c015801d0646023c153852b06da1c2c77a817117fe0392047c34d06960d2404787012126108a071c10b1935038652d90ad0d39036e228858481b305740a38138818724140ca40b79c3e3a740dd8e828157171c6534047808e05e44a74047808e24cc06480ab1ed60d844b581eb016d02ae06c80aa808f011c06c88e0808f036c0238967154e116c4b88f771281011e06d8179129e1a0c4b680470186250206dc96b01923dac0b280ab92822384023c0ab11f200ec0648047119225b2023c179129e0c8405580c9221e248447c83530d0625ac00d813f008d031e43d832a812f05e44858917018e025c4b880c909a213a40b084fb007623b206cc1650191025e04b81791215) (ReplayFast.packedGroup 6 0xcc02180ab0da6012c12080a8809700440198551052a1b4c8af810b01c6010e02580df008631a2025c389038a34da00fc5bd003e020412a4043817e028405440338da600441c48033017e0284066804701521022019c0431e6e004402585bb0b8e011c019811300da154414a8dd522be3cdc2248209124901b6008804702261544369800d22be042c81383891982122425a83fd00da192c234896e80db142c2b7404b80ea457a021c18122bd0086088866c802301e404a8f370132010c73a816d009606a4038841d16223a6c817801108ce05ec0a28def1b3a0edc8278f65201641ac2a18e091bb6008477282a301d201fc03640438132022c02140998086038c04c8094808701e404a8cc11e6e02140218ec48133071475c4043838a3ae42e380431d0d02163d7810b010a03b400280031e7e22c428483a108c605a204ac0791a5634fc2998551011602ec1d2408b814214cc660915f0da6042c00183a70316104c06f407980f234da03ec55b20d6021479f800301d901e603e8078810b06dc345407d8ac201f41de8ada80fb089c76a8cc1021606d40de8e3a80f315840e740778a8e02940ee407386be058a029cecf00a63afa013c0271d41018e04a8e9080bf025c12085f080b73d6c1d0888d0746142405d80ea80af2e2c16882dd05ae2da45e38b3b058a0c1c325909680ab028421484ab01bd00a610980291a5208cc6964053847634e201bc0e702a500b62a7854d02c500a6109824904d23ad2013cea704723a7a010ce751bb60844774401f808a08b42bf400b887a37fa000c125004200bc0eb800b006e000400f83e700ee00740138e3303761f3a013c757206e027c0f4401f800200dc0138021024a00bc0eb81f31eee40bc1588e0f0376399a000c037004e0084092802f03ae07cc0008029205e02147364001806e0494010802f033e12c424581d703e6002c01c812908ea0a1402e82b100f6007c14b807d00a6380c6f58e3900aa03a40b5802d0001014e02981bb1bb9014e2a28053037637ca029c05502b100de0138125025a3ddc1588e5880530494010802f07ce072a013c021005e04b401380291d4100be01c805f07ba01ea014c039021600a403d805b00be07cc0d78eca805306bc3e740278042049409683ab03ae07cc01380731bf5009e01081250756075c0f9854b00ae04a423a802700520a3481781af034238e2014c29b031a1c8c35b810901d20c62013c021024a0eac0eb81f30016152c02b816d025a04a423a8de71d4e03a4013828d00ee1c9c03e868f005200b40d58d871c5205ec73e402783e63a9c0ec823f01c63a8a010c125025a0394063803700a60a5c03c802f004e08e4031829b1d4e171c2e085bb1cfa3c247548eab004202f46e440639bf6380c2e381a71bf1009e017812d024a04dc029807900c600dc045829b18a6009c6ff408b805e04b4092813700a601e40318037192e009c750402f80f2014c01b80c7024a04b4094847507c20fac005807700fa00bc6ff829b1d4100be0b680570a960a3438f802f053601ca017cde71bf600bc074868880f300dc09b80c7024a04b423a8df71cb201e41f083eb1cca39b42a280550a4e19241468725018501e609b8053025a39640928df7053e39cc63a8297006e031c12080271cca08e473685c701c6170472680fb1cde00846b9840b008d009e066802680a700dc09b80c7024a04b409480e508ea014c6f08df71cb203a403c8f77011639b411c8e65225602160dd8e1080f30f841f58e651cda151402a814e80a700dc092812d00a637ec03c83eb00e501e601b812500a604b46fd813701ca3ddc0458073835e380a013c0270761014e0b68037026e031c094811d025a0394073847500a602147bb807900e6022c4a18f09146202d40c9408b8b8e16ec784822f04162b5203ccde700f2038c2e3884906d6378a042c05302da00dc0638125025a04a423a83e107d6002c03b807d00e6379c03cc1af1bd501ce01787ca80db1a2436a8190806f049401b8079003a1722031ceaf05360a747034037803602140b3801d026e04a408e8125025a090407280e700f23be40ca803700c6072c09f805f1fc2088c03b8409023603d40364037803a09040398037044501ce059842b0812011c18a80d5019e35ea031c08502ce007409b8129023a0494096824101ca039c2de821f039604fc0ca805f1fc2088c03b840902e601cc08d80f500c6029c30588291db102160b3801d026e031c096824101ca039c08580990b7a037c09f84a5043e065404282550372022c0f88178810b00140e9824f010906566d981939b9206bc6e941799f5200544538b13080a1a0c42180468133049404c801d03960f8c2e84175894a037a0b9cd871d46029c6e44137824a04da0acc0e9029f3f1c14640c7824a031c09bcf770561031e092812d1d3e031c0948de91bfa03a407384751cc2014c08486b90db22fac1dd8dfd00a6122c0cf8eb50a9e12bc227854b034e06440d08e85040a38c412a85bd0a6a0202063cdfd052e0a6c1588e6081871d6414c40a78866033c00e842b0812011a042c0a7015a02140bc4099800a003403d40758216037a036cb6f00da2e42013c4af004d01ce6cb86491b0d01b64f18bcd17ae1f845a1406385b21dd2021cd2b0352398a01ec0430aa215bc01e812d0252117a01ec5310a66)) (q (ReplayFast.packedGroup 6 0xce412f8045057619fa00dc14d003600048af802900b6040c0af40218ad215940048ca505720c44410805f0461006e005800101d600c41de906b20161ebc32986590b92166440e9126801700040b0800b025a00a407580fd029a037c0818f5a8017039c00080230332008c014812903da036c00585530041002e0118029024a003402a81ed003600040a98025058a0adc040823304d6002c5ad82dd16dd0096006802301b601540148129024a07b42a7856f0a5e102402b402380360004011814d1e8a00940758039111a0e9403d88850a7a017408780d9026a09c449a826b1675008e00083bd1fb600bc6d1902f1b5603fc827812e8037008c00d8fdb005e00041de83b9076e413c0018509025e0e9c07f8461010e229a00dc023029a00940758129003500960168fd8804700040a9819901b600a40f68125025201442a780218ade14c4021845f08de0b9c07982dd105d006e0b8819c802f154c175400d801a0004172814d01521da4014803f01d5003600082e50f820004172800d01520ee2006c5990002402c8af85c88003042c09e82410002005c00d815b001a039c1d18003222e3d6c446890504aa00947f085ca803b040404b401b804202440728001002e3d1400d810b06c600ec036881f0cfa00747ca8085061a0c1415781d7024e375a010c1030122112400080171e8a042c18b802102ee05a40908509090e3f2c79f807d01520c2c400402182161124081831701223d1429e87450196200200ec0e70892040c000801702ee416405785cb02b60952006d11720723d1410b84591e7616fc02d4001801a000405280e50482039c09c803d01c601d40ad803b1ce201b400e8020801b012400680010069003600680750036008c1209121007a038c00b8f3f022a02a407380e5046e182c0ad81f7007639c44408606801b006c03a80232242012401e80e3002e000406680350096018c79f85bf001a04540fb8f9500e2181a011c001002e012401e802300c6006c07c82410b7e038c01a843301ca058c3d4855b1e7e02a40ad803b102600646a680f1106e263c3d98a568047005c0248001006a012c01e80e3004600cc066804d0ab60ec479f800d219501360008017007a008c01985b702c5008e11b80170092000401a858100f2160411b8049000200d401e80e3002e008c12081b10b95008e01182370002366c02480171a9a160401a8f37007a090407285cb0cc2051c03480148047160411b80170092000401a804b007a038c00d808d048203342e58fe1001a3d7c1d88023087601ac0264079a08a172a024c001007a170403a801b021601e40668049108a199c0ef85d50ba61212024c07900ea006c08580490a621ffc4028606809300f4073801700f2170400882290cc22e7400b801b00ea00f407185c10b8e01e400882290cc2039401285bb02160dac5f4822b0256049c2459123007619f4149804880f3005c01e824101c63d0405485510b8e170400d80e701ca01e40f2917501c63d0405485bb0b8e023c1ef807f007639c203fc0e30076204c12d80191a8d01e601e80e7002e09047a0902700ea006c7bb807e807b01d400d80171eee090403c800100521b4c81380e7007a01fe88482f3025d01e6000803080eb047407f8103089211a400b810b00ea07841b1882280eb01e41b1807480f304740eb8123006901d608e80ff0036040c22484690bae005c0858ffd1e7e012c018800d10ba038c7d780718f360ec2020c5650b8e05d400f401d802e007488b85c10b8a018a00bc10b00ca060c03c8083048200740728001024e07bc048813d0396005c1da80710ada01041fb81db0c9a3f4c2e49037043e2cac2d58591083a033c0698661002a089405681a480e301e40938065039601d4252810b027a039c048800103de039400e808300e2056c7bb81f7018a210c792807f0116019401890370b5501c60ad800100f2049c04180e700ca0244072801d012a019400b806500ea1294062816700320264045803100e203c4530408b8ad6022a04cc06508fd025603c808300ca0b240b38241021604f4125834d05f20c847bb836d0fc60462041c0e712a2006c0328167028101fe03285d10b9a15ac0514079821604f40328079000201fc1f783b51eee066c2b5856d01ca059c00e80e702b601d406284a5011605541438083080a011c0158019013636bc0d68ce08107020c01580811cba06a4693408b82b616f412a8c0110bd020604082dd05a22522040c95705aa24f203fc0790ad601940488001075240dc00181f5022e066c1714079821604f400080650062024481b815b0abe368a038c53d00ca21840b781571e4501b6071825b028d019e03380a102bd019e01c888d0efa0e942fd806680bf08741278235068a0ad2025cc07197e09dc6504043814a2112008c033008600441248ed48023004401982031d91010e0198011040634ca019c01103ce00440e4803300860f940718f450b8e04040fe805f1559010e1f28d9880670f946cc80430c963b8c66080c9006637b43278ea904e618e412083e501c6171c7a28f5b03fa012a021c0111d9a010c6f683e51b323b9431c80cd01c63d147ad8e3b0296077423b8e05024e3aa413782410096171c0fe40439982010a025c43b219e0272021c0c90067099c057401180220e240e8915f0216154414a86d30022) (ReplayFast.packedGroup 5 0x48af82e512ea20ec00a80e7002e047c30e82e922a60af40104017825e193c34840158b8e16ec0738017002a2b2c48240158c3a24141ae80b88027002c00480e3001a1df400280e5000603041f2878701550036006800b001216ec06486c6801b00340738001001600248af85c70b820b94071802b01ba3a4c74280fb025a21ac6bd8e7d081604940948056801b003431c8001001600242e385c105ca038c00980a50272079405690fb0021004e2dd80b10076203c00a401183fa0072006c00d0002002c004915f0b8e16ec17280e301ce039400f80c5002203ec02980dd19ce083400c824b12390046072800b001a006c00f80c500121594000915f0b8e16ec2e080e30026008c00880dd19b23084023840b1a51008e03581fd025204b410d80890672097a009c0e7120a0374096918d2096004c70f401f8016032485f401b801600242e380e501ce2e6c0ad80c503722c246e0824312e90036000800b0012457c2e385bb05ca038c037805301ba003405480e51f2e0ccc068820d0033038c2e385bb0b82006401d88ee80330e3c05681cd02fa2f4444d40158b7602c401d810d11e9003600580090b8e00048af806f01ba16ec2e080c901ce03940ad803b0cfa01ac738400980020584072800d00de0024000800b05ca038c219815b0076031400d823700320e2401c8831111a3d141d285cb01ce1424285853d00da04b42c681fd011a00547d48901148a090c50d40158372262c00a918b0d3a1b04394864900b1006600d80e50016056c062803b001a002412680e7025a39c4013813906d6006447a401b81ca006c004800b01ae16fc07e86c701f200ec006812d146e009a00dc00b007603f4072800d0012038c00080391e8a0e9429e8129025a006c2df830102c5006e1488de31c3e02dc0a882751451003600580e3006a3d14006813b01fa056c43f9126801b002c07180351e8a03f40ad91271e3a08542df81c08013000400580e3001a002432c865b20d600d47a29017025e0af46d14009801a00041778009006a0ef41dc83b7000614240c4912680130ba417782f1001a000400580090a8e038c7a2801b003e0e94284815b032e449a00fc6531e8a000c355912680371ebc7a280610a7a0e940728b311426041c00d825d1355006e50981bd1a590036096800b01c6196c0068039210100360058001201e039417280e301f60cb401d898b11f6024c528400b8002002c00d8067025a003406d82c70cb1003600580e500363c242b480e7001a16f400f851b00e5007e2e185690aca007c2558040801b002c00d812d00ce00047fc81ed0ad21594094800d03d606cc027821b2096))) (q (q (ReplayFast.packedGroup 4 0x240738241139a001c2738133000603f40ae815b01ca001407380150126002c0708ae4802b0cbc00180fd02ba056c0a68007000a039c5708b8d0fae111c41a8aa715362d6c593833903860b840bf826c80271a0c12089eb0646001c00884e7000603f40ae815b029a00140098bcd15fe1f5c62f80f7156a1b2477a82c90d661c2c77e8ff701de2d0c19c83fb16de30240e1401382b6001c0028093143e1aec77a8c0d1611004607280110d062982008c0e501ce28fa006c6c90d66039c5ce80e7048204e434f400b8d3a1afc39a86bb0996197422385e30e0e1004141400981ce2e6a003c001006d001600289770012001c0a6800b17fe041438289428017039400082e50006019407388d701fa056c0ae88ef223e23f41a5868314ce2404478856d02ca0a8463b400981ca001c191800501ce3bd4385800902b623bc4098a890e0a23ca004c00105ca238c0018007029a011c004896f01fa0572004c4e70d921acc00184470d063fdc0048975126a0bbc2f08c4080130cbc09884c70d661dc484781430806198a003c0e712a1001600180650291000e00580010012170403b800b0012171c2e080e3001a3d141f28013000618e400840038026002c00480e3001a1df40028f5b01ca000c06085c70b8244bc7a283e503fa001c3c380af0a66) (ReplayFast.packedGroup 2 0x310432c8241000212041ee855b077e3cac097800f0442368a002c0e5000601940a4800914c600240018065029209044f6800b001203f4001806501be12dc0a4814d000e0014073818709ce317c0c286c90d66071c0c78aac8017001c2738009000601940a4815b029a039c0028aed001a317a004c0110026)) (q (ReplayFast.packedGroup 1 0x194000800707ee1b447a54007800a001c1778dab0006019409681d505d215b41034007800600142b68065188214f400383ed0345001e00280030ada) (ReplayFast.packedGroup 0 0x180050ada))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27339 : (runProg 6 (evenMask 217) (s27339,get4 s27339 0) p27339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h20 h39 h44 h64 h72 h76 h80 h103 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27339 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4334,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1146,Z5211,Z1146,Z1146⟩,⟨Z1930,Z5990,Z1930,Z1930⟩,⟨Z2989,(R (R Z7370 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4559 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1337,Z5428,Z1337,Z1337⟩,⟨Z2232,Z6454,Z2232,Z2232⟩,⟨(R u64 Z3276 64),Z7638,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z510,(R Z4781 u72 72),Z510,Z510⟩,⟨(R u29 Z1477 29),Z5557,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2492 49),Z6806,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3591⟩,⟨⟨Z928,(R Z4901 u72 72),Z928,Z928⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5699,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2734,Z6982,Z2734,Z2734⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨Z35,(R (R Z4390 u39 39) u103 103),Z35,Z35⟩,⟨Z1181,Z5237,Z1181,Z1181⟩,⟨Z1966,(R (R Z6074 u44 44) u108 108),Z1966,Z1966⟩,⟨(R u127 Z3031 127),Z7506,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z290,(R (R Z4623 u39 39) u103 103),Z290,Z290⟩,⟨Z1374,Z5458,Z1374,Z1374⟩,⟨(R u109 Z2313 109),(R (R Z6542 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,(R (R Z7698 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4817 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1503 29),Z5595,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2518 113),Z6831,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3645⟩,⟨⟨(R u20 Z991 20),Z5100,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1759,Z5735,Z1759,Z1759⟩,⟨Z2785,Z7041,Z2785,Z2785⟩,(R Z4022 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4442,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1207 20),Z5261,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u120 Z2070 120),Z6182,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3061,(R (R Z7550 u44 44) u108 108),Z3061,Z3061⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4667,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1408,Z5494,Z1408,Z1408⟩,⟨(R u45 Z2334 45),(R (R Z6634 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3455,(R (R Z7751 u44 44) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R Z694 u16 16),(R Z4840 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1535 93),Z5620,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2558 113),Z6871,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3733⟩,⟨⟨(R u20 Z1007 20),Z5127,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1818,(R (R Z5789 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u120 Z2878 120),(R (R Z7111 u44 44) u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4507,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R (R Z5289 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,(R (R Z6374 u44 44) u108 108),Z2171,Z2171⟩,⟨(R u64 Z3169 64),(R (R Z7590 u44 44) u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4759 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u76 Z1442 76),Z5533,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2382,Z6736,Z2382,Z2382⟩,⟨Z3528,(R (R Z7821 u44 44) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4863 u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5658,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2628,Z6947,Z2628,Z2628⟩,Z3823⟩,⟨⟨Z1114,Z5160,Z1114,Z1114⟩,⟨Z1851,(R (R Z5825 u39 39) u103 103),Z1851,Z1851⟩,⟨Z2946,(R (R Z7220 u44 44) u108 108),Z2946,Z2946⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4350,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,Z5217,Z1154,Z1154⟩,⟨Z1940,(R (R Z6003 u44 44) u108 108),Z1940,Z1940⟩,⟨Z2994,Z7383,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4590 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,Z5436,Z1353,Z1353⟩,⟨(R Z2238 u108 108),Z6470,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3319,Z7648,Z3319,Z3319⟩⟩,⟨⟨(R Z536 u12 12),(R Z4801 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5563 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩,⟨⟨(R Z933 u84 84),Z5064,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1712,Z5712,Z1712,Z1712⟩,⟨(R u120 Z2763 120),Z6986,(R u120 Z2763 120),(R u120 Z2763 120)⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4403,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1194,Z5244,Z1194,Z1194⟩,⟨Z1972,Z6087,Z1972,Z1972⟩,⟨Z3035,(R (R Z7515 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4631 u39 39) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1383,Z5464,Z1383,Z1383⟩,⟨(R u109 Z2318 109),Z6570,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3385,(R (R Z7713 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4823 u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),(R (R Z6841 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3656⟩,⟨⟨(R u20 Z995 20),Z5108,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1763,Z5750,Z1763,Z1763⟩,⟨(R u120 Z2817 120),Z7084,(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4462,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1215,Z5268,Z1215,Z1215⟩,⟨(R u109 Z2110 109),Z6238,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z3070 64),Z7568,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z352 u103 103),Z4688,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1413,Z5501,Z1413,Z1413⟩,⟨(R u45 Z2338 45),Z6662,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,Z7771,Z3462,Z3462⟩⟩,⟨⟨(R u80 Z711 80),(R Z4846 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1554 29),(R (R Z5629 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2589 49),Z6890,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3756⟩,⟨⟨Z1042,Z5135,Z1042,Z1042⟩,⟨Z1824,(R (R Z5794 u39 39) u103 103),Z1824,Z1824⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7121 u44 44) u108 108),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4523 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1309,Z5300,Z1309,Z1309⟩,⟨(R Z2183 u108 108),Z6402,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7605 u44 44) u108 108),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4765 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1449 76),Z5537,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2409 109),Z6742,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3536,Z7833,Z3536,Z3536⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4871 u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1606,(R (R Z5672 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u120 Z2665 120),Z6953,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3856⟩,⟨⟨Z1119,(R (R Z5167 u39 39) u103 103),Z1119,Z1119⟩,⟨Z1860,(R (R Z5835 u39 39) u103 103),Z1860,Z1860⟩,⟨Z2965,(R (R Z7250 u44 44) u108 108),Z2965,Z2965⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4362,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,Z5225,Z1167,Z1167⟩,⟨Z1950,Z6031,Z1950,Z1950⟩,⟨Z2998,(R (R Z7494 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z261,Z4603,Z261,Z261⟩,⟨Z1357,Z5443,Z1357,Z1357⟩,⟨(R u45 Z2297 45),Z6498,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,(R (R Z7667 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z544 76),(R (R (R Z4805 u39 39) u72 72) u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1491 93),Z5574,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2510 113),Z6818,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3617⟩,⟨⟨Z962,Z5071,Z962,Z962⟩,⟨Z1736,Z5722,Z1736,Z1736⟩,⟨(R u120 Z2772 120),(R (R Z7002 u44 44) u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R Z4003 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4414,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1198,(R (R Z5250 u39 39) u103 103),Z1198,Z1198⟩,⟨Z1976,Z6122,Z1976,Z1976⟩,⟨(R u127 Z3042 127),(R (R Z7524 u44 44) u108 108),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4640 u39 39) u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1394,Z5475,Z1394,Z1394⟩,⟨(R u109 Z2324 109),Z6579,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,Z7718,Z3395,Z3395⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4828 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),Z5606,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),Z6857,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3690⟩,⟨⟨(R u20 Z999 20),Z5116,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1791 u39 39),Z5759,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u127 Z2828 127),Z7096,(R u127 Z2828 127),(R u127 Z2828 127)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4483 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u120 Z1236 120),(R (R Z5277 u39 39) u103 103),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u109 Z2122 109),Z6262,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3093,Z7573,Z3093,Z3093⟩⟩,⟨⟨Z359,Z4704,Z359,Z359⟩,⟨(R u20 Z1418 20),Z5516,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2358 109),Z6717,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3467,(R (R Z7779 u44 44) u108 108),Z3467,Z3467⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4851 u39 39) u72 72) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),Z5640,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2604 113),Z6903,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3762⟩,⟨⟨(R u93 Z1077 93),Z5143,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z5804,Z1831,Z1831⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R Z7145 u44 44) u108 108),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩,Z4172⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4530,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1322,Z5419,Z1322,Z1322⟩,⟨Z2187,Z6414,Z2187,Z2187⟩,⟨(R u127 Z3254 127),(R (R Z7614 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z466,(R Z4771 u72 72),Z466,Z466⟩,⟨(R u76 Z1458 76),(R (R Z5543 u39 39) u103 103),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6772 u44 44) u108 108),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1644 80),Z5678,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2681,Z6963,Z2681,Z2681⟩,Z3874⟩,⟨⟨Z1133,Z5175,Z1133,Z1133⟩,⟨Z1867,Z5855,Z1867,Z1867⟩,⟨Z2978,Z7311,Z2978,Z2978⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4378,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1172,Z5230,Z1172,Z1172⟩,⟨Z1957,Z6058,Z1957,Z1957⟩,⟨(R u127 Z3026 127),Z7501,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z270,Z4614,Z270,Z270⟩,⟨Z1362,Z5451,Z1362,Z1362⟩,⟨(R u45 Z2302 45),Z6510,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3339,(R (R Z7671 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z551,(R Z4811 u72 72),Z551,Z551⟩,⟨(R (R u93 Z1499 93) u125 125),Z5584,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2514 113),Z6823,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3633⟩,⟨⟨(R Z985 u84 84),(R (R Z5094 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1752,(R (R Z5727 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u120 Z2776 120),(R (R Z7017 u44 44) u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4427,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1202 20),Z5256,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2048,(R (R Z6142 u44 44) u108 108),Z2048,Z2048⟩,⟨Z3052,(R (R Z7546 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z314,Z4655,Z314,Z314⟩,⟨Z1403,(R (R Z5483 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u45 Z2330 45),Z6614,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3428,Z7743,Z3428,Z3428⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4835 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5612,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2554 113),(R (R Z6865 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716⟩,⟨⟨(R u20 Z1003 20),Z5121,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1813 u103 103),(R (R Z5766 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2870 120),Z7105,(R u120 Z2870 120),(R u120 Z2870 120)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4496,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),Z5283,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2157 u44 44),Z6354,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7581 u44 44) u108 108),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z366,(R Z4754 u72 72),Z366,Z366⟩,⟨Z1426,Z5527,Z1426,Z1426⟩,⟨(R u109 Z2362 109),(R (R Z6724 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3505,(R (R Z7800 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4857 u72 72),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1582 93),Z5653,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2614 113),Z6911,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3799⟩,⟨⟨Z1095,(R (R Z5149 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1845,(R (R Z5818 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u113 Z2933 113),(R (R Z7155 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4183⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4548,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1329,(R (R Z5423 u39 39) u103 103),Z1329,Z1329⟩,⟨(R Z2210 u44 44),Z6430,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7633,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4775 u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1472 29),(R (R Z5551 u39 39) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u80 Z2476 80),(R (R Z6799 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3575⟩,⟨⟨(R u20 Z894 20),(R Z4884 u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5685 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2714 113),Z6974,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3878⟩,⟨⟨Z1142,Z5184,Z1142,Z1142⟩,⟨(R u109 Z1905 109),Z5974,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2985,(R (R Z7336 u44 44) u108 108),Z2985,Z2985⟩,Z4316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4336,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1147,Z5212,Z1147,Z1147⟩,⟨Z1934,Z5994,Z1934,Z1934⟩,⟨Z2990,(R (R Z7377 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4560 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1342,Z5432,Z1342,Z1342⟩,⟨Z2235,Z6458,Z2235,Z2235⟩,⟨(R u64 Z3277 64),Z7640,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z512,(R Z4782 u72 72),Z512,Z512⟩,⟨(R u29 Z1483 29),(R (R Z5559 u39 39) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2493 49),Z6807,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3593⟩,⟨⟨(R Z930 u84 84),Z5058,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5700,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2754,Z6983,Z2754,Z2754⟩,(R Z3982 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4392 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,(R (R Z5239 u39 39) u103 103),Z1184,Z1184⟩,⟨Z1967,Z6078,Z1967,Z1967⟩,⟨(R u127 Z3032 127),Z7507,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z292,(R (R Z4627 u39 39) u103 103),Z292,Z292⟩,⟨Z1380,Z5459,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R (R Z6543 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,(R (R Z7705 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1504 29),Z5596,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2519 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3647⟩,⟨⟨(R u20 Z992 20),Z5103,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1760,Z5736,Z1760,Z1760⟩,⟨Z2787,Z7055,Z2787,Z2787⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4452,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1209,Z5263,Z1209,Z1209⟩,⟨(R u120 Z2073 120),Z6202,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u64 Z3063 64),Z7552,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4668,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1409,Z5496,Z1409,Z1409⟩,⟨(R u45 Z2335 45),(R (R Z6642 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3456,(R (R Z7752 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4841 u39 39) u72 72) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1536 93),Z5622,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2575,Z6887,Z2575,Z2575⟩,Z3735⟩,⟨⟨(R u20 Z1008 20),(R (R Z5130 u39 39) u103 103),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1819,(R (R Z5790 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u120 Z2879 120),Z7112,(R u120 Z2879 120),(R u120 Z2879 120)⟩,Z4150⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4515,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,Z6378,Z2179,Z2179⟩,⟨Z3183,Z7592,Z3183,Z3183⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4760 u39 39) u72 72) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1443,(R (R Z5534 u39 39) u103 103),Z1443,Z1443⟩,⟨(R u45 Z2383 45),Z6737,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3530,(R (R Z7824 u44 44) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4866 u72 72),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1593 93),Z5661,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2649 u56 56),Z6948,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3825⟩,⟨⟨Z1116,Z5162,Z1116,Z1116⟩,⟨Z1854,(R (R Z5826 u39 39) u103 103),Z1854,Z1854⟩,⟨Z2958,(R (R Z7231 u44 44) u108 108),Z2958,Z2958⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4351,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,Z5219,Z1155,Z1155⟩,⟨Z1943,Z6006,Z1943,Z1943⟩,⟨Z2995,Z7489,Z2995,Z2995⟩⟩,⟨⟨Z244,(R (R Z4591 u39 39) u103 103),Z244,Z244⟩,⟨Z1354,Z5438,Z1354,Z1354⟩,⟨(R Z2239 u108 108),Z6474,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3320,(R (R Z7653 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z539 76),(R Z4802 u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1487 93),(R (R Z5564 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),Z6812,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3614⟩,⟨⟨Z934,(R (R Z5065 u39 39) u103 103),Z934,Z934⟩,⟨Z1723,(R (R Z5717 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u120 Z2764 120),Z6987,(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4404,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1195,Z5245,Z1195,Z1195⟩,⟨Z1973,Z6114,Z1973,Z1973⟩,⟨(R u127 Z3037 127),Z7516,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4632 u39 39) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1386,Z5468,Z1386,Z1386⟩,⟨(R u109 Z2319 109),(R (R Z6574 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3390,(R (R Z7714 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4824 u72 72),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1508 29),Z5601,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2530 49),Z6843,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3675⟩,⟨⟨(R u20 Z996 20),Z5109,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1765,(R (R Z5753 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7088 u44 44) u108 108),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩,(R Z4039 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4470,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1218 20),(R (R Z5269 u39 39) u103 103),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2115 109),Z6242,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3080,Z7570,Z3080,Z3080⟩⟩,⟨⟨Z354,Z4699,Z354,Z354⟩,⟨Z1414,Z5506,Z1414,Z1414⟩,⟨(R u45 Z2339 45),Z6666,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3463,(R (R Z7776 u44 44) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z722,(R Z4847 u72 72),Z722,Z722⟩,⟨(R u29 Z1555 29),(R (R Z5630 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2591 49),Z6893,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3758⟩,⟨⟨(R u29 Z1044 29),Z5136,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z5797,Z1825,Z1825⟩,⟨(R (R u120 Z2888 120) u128 128),Z7122,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩,(R (R Z4158 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4524 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1310,Z5304,Z1310,Z1310⟩,⟨(R Z2184 u108 108),Z6403,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7606,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4766 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1451 76),Z5539,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6743,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3538⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4873 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1624 64),Z5674,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u120 Z2666 120),Z6956,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3861⟩,⟨⟨Z1121,(R (R Z5169 u39 39) u103 103),Z1121,Z1121⟩,⟨Z1863,Z5840,Z1863,Z1863⟩,⟨Z2973,(R (R Z7272 u44 44) u108 108),Z2973,Z2973⟩,(R (R Z4222 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4364,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1169,Z5226,Z1169,Z1169⟩,⟨Z1951,Z6046,Z1951,Z1951⟩,⟨Z2999,Z7495,Z2999,Z2999⟩⟩,⟨⟨Z262,Z4604,Z262,Z262⟩,⟨Z1358,Z5445,Z1358,Z1358⟩,⟨(R u45 Z2298 45),Z6499,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,(R (R Z7668 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z545 76),(R Z4806 u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1493 93),Z5575,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),Z6819,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3618⟩,⟨⟨Z980,Z5091,Z980,Z980⟩,⟨Z1749,Z5723,Z1749,Z1749⟩,⟨(R u120 Z2773 120),Z7003,(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4416,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1199,Z5252,Z1199,Z1199⟩,⟨Z2030,Z6126,Z2030,Z2030⟩,⟨(R u127 Z3043 127),(R (R Z7532 u44 44) u108 108),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z300,(R (R Z4642 u39 39) u103 103),Z300,Z300⟩,⟨Z1395,Z5476,Z1395,Z1395⟩,⟨(R u109 Z2326 109),(R (R Z6602 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3397,Z7720,Z3397,Z3397⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4829 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),Z5608,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2551 113),Z6858,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3691⟩,⟨⟨(R u20 Z1000 20),Z5118,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1799,(R (R Z5762 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u127 Z2831 127),(R (R Z7100 u44 44) u108 108),(R u127 Z2831 127),(R u127 Z2831 127)⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4484 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u120 Z1242 120),Z5278,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2133,(R (R Z6266 u44 44) u108 108),Z2133,Z2133⟩,⟨(R (R Z3099 u108 108) u128 128),Z7575,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z360,Z4722,Z360,Z360⟩,⟨Z1420,Z5521,Z1420,Z1420⟩,⟨(R u109 Z2359 109),Z6718,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3496,(R (R Z7797 u44 44) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R Z748 u16 16),(R Z4852 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z5644,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2605 113),Z6905,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3763⟩,⟨⟨(R u93 Z1082 93),Z5145,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z5808,Z1834,Z1834⟩,⟨(R u113 Z2921 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4178⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4535,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1323,Z5420,Z1323,Z1323⟩,⟨(R Z2188 u108 108),Z6418,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3255 127),(R (R Z7616 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z478,(R Z4772 u72 72),Z478,Z478⟩,⟨(R Z1461 u84 84),Z5544,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨Z2435,Z6793,Z2435,Z2435⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4878 u39 39) u72 72) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1646 80),(R (R Z5680 u39 39) u103 103),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2682 49),(R (R Z6964 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3875⟩,⟨⟨Z1134,Z5176,Z1134,Z1134⟩,⟨(R Z1868 u108 108),Z5866,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2979,(R (R Z7313 u44 44) u108 108),Z2979,Z2979⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4379,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1173,Z5232,Z1173,Z1173⟩,⟨Z1960,Z6062,Z1960,Z1960⟩,⟨Z3028,Z7502,Z3028,Z3028⟩⟩,⟨⟨Z281,Z4615,Z281,Z281⟩,⟨Z1368,Z5455,Z1368,Z1368⟩,⟨(R u45 Z2303 45),Z6534,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3351,Z7673,Z3351,Z3351⟩⟩,⟨⟨Z554,(R Z4814 u72 72),Z554,Z554⟩,⟨Z1500,Z5589,Z1500,Z1500⟩,⟨(R u113 Z2515 113),Z6824,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩,⟨⟨(R Z986 u84 84),Z5096,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1754,(R (R Z5729 u39 39) u103 103),Z1754,Z1754⟩,⟨Z2777,(R (R Z7019 u44 44) u108 108),Z2777,Z2777⟩,(R (R (R Z4018 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4438 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1203,Z5258,Z1203,Z1203⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6143 u44 44) u108 108),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u64 Z3053 64),(R (R Z7547 u44 44) u108 108),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z323 u39 39),Z4662,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1404,(R (R Z5485 u39 39) u103 103),Z1404,Z1404⟩,⟨(R u45 Z2331 45),Z6618,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,(R (R Z7748 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4836 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2555 113),(R (R Z6866 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3718⟩,⟨⟨(R u20 Z1004 20),Z5122,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1814 u103 103),Z5769,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2872 120),Z7107,(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4502,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1281 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2158 u44 44),Z6358,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7582,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z369,(R Z4755 u72 72),Z369,Z369⟩,⟨(R u20 Z1428 20),Z5529,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2363 109),Z6725,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3506,(R (R Z7801 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u80 Z806 80),(R Z4859 u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5654,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2615 113),Z6924,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3817⟩,⟨⟨Z1107,(R (R Z5157 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1847,(R (R Z5820 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2934 113),Z7158,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4184⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4553,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1330,Z5424,Z1330,Z1330⟩,⟨(R Z2211 u44 44),Z6434,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7635,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z498 76),(R (R (R Z4776 u39 39) u72 72) u103 103),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1473 29),Z5552,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6800,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3577⟩,⟨⟨Z908,(R Z4886 u72 72),Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5688,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2719 113),(R (R Z6975 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3879⟩,⟨⟨Z1143,Z5185,Z1143,Z1143⟩,⟨(R u109 Z1906 109),Z5978,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2986,(R (R Z7346 u44 44) u108 108),Z2986,Z2986⟩,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4338 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,Z5213,Z1148,Z1148⟩,⟨Z1936,Z5998,Z1936,Z1936⟩,⟨Z2991,(R (R Z7378 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z227 65),Z4572,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1347,Z5434,Z1347,Z1347⟩,⟨(R Z2236 u108 108),Z6462,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 Z3280 64),(R (R Z7645 u44 44) u108 108),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z531,(R Z4799 u72 72),Z531,Z531⟩,⟨(R u93 Z1484 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2498 49),Z6808,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3594⟩,⟨⟨(R Z931 u84 84),Z5059,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5705,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2756 u56 56),Z6984,(R Z2756 u56 56),(R Z2756 u56 56)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4396,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1186,Z5240,Z1186,Z1186⟩,⟨Z1969,Z6082,Z1969,Z1969⟩,⟨Z3033,Z7509,Z3033,Z3033⟩⟩,⟨⟨Z293,(R (R Z4628 u39 39) u103 103),Z293,Z293⟩,⟨Z1381,Z5461,Z1381,Z1381⟩,⟨(R u109 Z2315 109),Z6546,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,Z7706,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4819 u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1505 29),Z5598,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),Z6833,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3649⟩,⟨⟨(R u20 Z993 20),Z5104,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1761,Z5744,Z1761,Z1761⟩,⟨(R (R Z2810 u39 39) u56 56),Z7082,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1212 20),Z5265,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6206 u44 44) u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u64 Z3065 64),Z7554,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4675,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1410,Z5497,Z1410,Z1410⟩,⟨(R u45 Z2336 45),(R (R Z6647 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,Z7754,Z3458,Z3458⟩⟩,⟨⟨Z696,(R Z4842 u72 72),Z696,Z696⟩,⟨Z1552,(R (R Z5626 u39 39) u103 103),Z1552,Z1552⟩,⟨(R u49 Z2578 49),Z6888,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3737⟩,⟨⟨(R u20 Z1009 20),Z5132,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1821,(R (R Z5791 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u120 Z2882 120),Z7115,(R u120 Z2882 120),(R u120 Z2882 120)⟩,Z4154⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4519,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1304,Z5296,Z1304,Z1304⟩,⟨Z2180,Z6382,Z2180,Z2180⟩,⟨Z3202,(R (R Z7598 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R Z378 u16 16),(R Z4761 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u76 Z1445 76),Z5535,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2386 45),Z6740,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3531,(R (R Z7825 u44 44) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5664 u39 39) u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u120 Z2659 120),Z6949,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3830⟩,⟨⟨Z1117,Z5163,Z1117,Z1117⟩,⟨Z1856,(R (R Z5829 u39 39) u103 103),Z1856,Z1856⟩,⟨Z2959,Z7235,Z2959,Z2959⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4352,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,Z5223,Z1158,Z1158⟩,⟨Z1946,Z6014,Z1946,Z1946⟩,⟨Z2996,Z7490,Z2996,Z2996⟩⟩,⟨⟨Z247,(R (R Z4592 u39 39) u103 103),Z247,Z247⟩,⟨Z1355,Z5440,Z1355,Z1355⟩,⟨(R Z2240 u108 108),Z6478,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3323,(R (R Z7660 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z542 76),(R Z4803 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1489 93),Z5567,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),Z6813,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3615⟩,⟨⟨Z936,Z5068,Z936,Z936⟩,⟨Z1734,Z5718,Z1734,Z1734⟩,⟨Z2770,(R (R Z6994 u44 44) u108 108),Z2770,Z2770⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4410,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1196,Z5247,Z1196,Z1196⟩,⟨Z1974,Z6118,Z1974,Z1974⟩,⟨(R u127 Z3038 127),Z7517,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4638 u39 39) u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1390,(R (R Z5473 u39 39) u103 103),Z1390,Z1390⟩,⟨(R u109 Z2321 109),(R (R Z6575 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3392,(R (R Z7715 u44 44) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4826 u72 72),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1509 29),Z5603,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2532 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3677⟩,⟨⟨(R u20 Z997 20),Z5110,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1788 u39 39),Z5756,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 Z2820 120),Z7089,(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4471,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1229,Z5270,Z1229,Z1229⟩,⟨(R u109 Z2116 109),Z6246,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3082,(R (R Z7571 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z356,Z4702,Z356,Z356⟩,⟨(R u20 Z1415 20),Z5511,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2356 109),Z6713,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,(R (R Z7777 u44 44) u108 108),Z3464,Z3464⟩⟩,⟨⟨Z724,(R Z4849 u72 72),Z724,Z724⟩,⟨(R u29 Z1556 29),Z5633,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2602 113),(R (R Z6894 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3759⟩,⟨⟨(R u93 Z1070 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z5799,Z1828,Z1828⟩,⟨(R (R u120 Z2890 120) u128 128),(R (R Z7130 u44 44) u108 108),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩,(R (R Z4159 u39 39) u103 103)⟩⟩,⟨⟨⟨Z139,Z4526,Z139,Z139⟩,⟨Z1315,Z5305,Z1315,Z1315⟩,⟨(R Z2185 u108 108),Z6406,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7612 u44 44) u108 108),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z455,(R Z4769 u72 72),Z455,Z455⟩,⟨Z1452,Z5540,Z1452,Z1452⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6745,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4874 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u16 16),Z5675,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u120 Z2671 120),Z6959,(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3866⟩,⟨⟨Z1124,(R (R Z5170 u39 39) u103 103),Z1124,Z1124⟩,⟨(R Z1865 u108 108),Z5844,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2975,(R (R Z7273 u44 44) u108 108),Z2975,Z2975⟩,(R (R Z4223 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4370,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1170,(R (R Z5227 u39 39) u103 103),Z1170,Z1170⟩,⟨Z1953,Z6050,Z1953,Z1953⟩,⟨Z3009,Z7496,Z3009,Z3009⟩⟩,⟨⟨Z263,Z4610,Z263,Z263⟩,⟨Z1359,(R (R Z5446 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u45 Z2299 45),Z6502,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3335,(R (R Z7669 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z547 76),(R Z4808 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1494 93),Z5578,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),Z6821,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩,⟨⟨(R Z983 u84 84),Z5092,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1750,(R (R Z5725 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u120 Z2774 120),(R (R Z7009 u44 44) u108 108),(R u120 Z2774 120),(R u120 Z2774 120)⟩,(R Z4007 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4422,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1200,Z5253,Z1200,Z1200⟩,⟨Z2043,Z6130,Z2043,Z2043⟩,⟨(R u127 Z3044 127),Z7535,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z302,(R (R Z4643 u39 39) u103 103),Z302,Z302⟩,⟨Z1400,Z5478,Z1400,Z1400⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6603 u44 44) u108 108),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3422,(R (R Z7734 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),(R (R Z5609 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2552 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3710⟩,⟨⟨(R u20 Z1001 20),(R (R Z5119 u39 39) u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1800,(R (R Z5763 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u120 Z2867 120),Z7101,(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4486,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5280,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2136,Z6270,Z2136,Z2136⟩,⟨(R Z3100 u128 128),Z7578,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z363,Z4723,Z363,Z363⟩,⟨(R u20 Z1422 20),(R (R Z5524 u39 39) u103 103),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 Z2360 109),Z6719,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3500,(R (R Z7798 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z758 80),(R Z4854 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1580 93),Z5645,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),Z6906,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3764⟩,⟨⟨(R u93 Z1083 93),Z5146,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z5809,Z1837,Z1837⟩,⟨(R u113 Z2927 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4179⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4543,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1327,Z5421,Z1327,Z1327⟩,⟨Z2189,(R (R Z6422 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u127 Z3256 127),Z7618,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4773 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1469 29),Z5546,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6794,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3569⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4880 u39 39) u72 72) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1649 80),(R (R Z5682 u39 39) u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2708 113),Z6965,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3876⟩,⟨⟨Z1135,Z5178,Z1135,Z1135⟩,⟨(R Z1869 u108 108),Z5954,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2983,Z7318,Z2983,Z2983⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1175,Z5233,Z1175,Z1175⟩,⟨Z1962,Z6066,Z1962,Z1962⟩,⟨Z3029,Z7503,Z3029,Z3029⟩⟩,⟨⟨Z282,Z4616,Z282,Z282⟩,⟨Z1369,(R (R Z5456 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u45 Z2304 45),Z6538,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3352,Z7675,Z3352,Z3352⟩⟩,⟨⟨Z556,(R Z4815 u72 72),Z556,Z556⟩,⟨(R u29 Z1501 29),(R (R Z5590 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),Z6826,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3642⟩,⟨⟨Z988,Z5097,Z988,Z988⟩,⟨Z1755,(R (R Z5730 u39 39) u103 103),Z1755,Z1755⟩,⟨Z2778,Z7022,Z2778,Z2778⟩,(R (R (R Z4019 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4439 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1204,Z5259,Z1204,Z1204⟩,⟨Z2067,Z6146,Z2067,Z2067⟩,⟨Z3054,(R (R Z7548 u44 44) u108 108),Z3054,Z3054⟩⟩,⟨⟨(R Z325 u39 39),Z4663,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1406,(R (R Z5486 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u45 Z2332 45),Z6622,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3452,(R (R Z7749 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z671,(R Z4838 u72 72),Z671,Z671⟩,⟨(R u93 Z1533 93),Z5618,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2556 113),(R (R Z6867 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3719⟩,⟨⟨(R u20 Z1005 20),Z5124,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1815,Z5780,Z1815,Z1815⟩,⟨(R u120 Z2873 120),Z7108,(R u120 Z2873 120),(R u120 Z2873 120)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4503,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1286 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2159 u44 44),Z6362,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7583,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z372,(R Z4757 u72 72),Z372,Z372⟩,⟨(R u20 Z1431 20),Z5530,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2364 109),Z6734,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3512,(R (R Z7818 u44 44) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1590 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),(R (R Z6925 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3818⟩,⟨⟨Z1108,Z5158,Z1108,Z1108⟩,⟨Z1848,(R (R Z5821 u39 39) u103 103),Z1848,Z1848⟩,⟨(R u113 Z2939 113),(R (R Z7208 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4194⟩⟩,⟨⟨⟨Z194,Z4556,Z194,Z194⟩,⟨Z1332,Z5425,Z1332,Z1332⟩,⟨(R Z2212 u44 44),Z6438,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7636 u44 44) u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4777 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1474 29),Z5554,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2490 49),Z6801,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3578⟩,⟨⟨Z926,(R Z4895 u72 72),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5693,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2720 113),Z6976,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3881⟩,⟨⟨Z1144,Z5208,Z1144,Z1144⟩,⟨(R Z1920 u103 103),Z5982,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2987,(R (R Z7355 u44 44) u108 108),Z2987,Z2987⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4340 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1149,(R (R Z5214 u39 39) u103 103),Z1149,Z1149⟩,⟨Z1937,(R (R Z6002 u44 44) u108 108),Z1937,Z1937⟩,⟨Z2993,(R (R Z7381 u44 44) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4589 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1348,(R (R Z5435 u39 39) u103 103),Z1348,Z1348⟩,⟨(R Z2237 u108 108),(R (R Z6466 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 Z3283 64),Z7647,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4800 u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2501 49),Z6810,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3595⟩,⟨⟨(R Z932 u84 84),Z5062,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5709 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2762 120),(R (R Z6985 u44 44) u108 108),(R u120 Z2762 120),(R u120 Z2762 120)⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4402,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,Z5242,Z1193,Z1193⟩,⟨Z1971,Z6086,Z1971,Z1971⟩,⟨Z3034,Z7513,Z3034,Z3034⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4630 u39 39) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1382,Z5462,Z1382,Z1382⟩,⟨(R u109 Z2317 109),Z6554,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3384,(R (R Z7712 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4821 u72 72),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1506 29),Z5599,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2525 49),Z6834,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3651⟩,⟨⟨(R u20 Z994 20),(R (R Z5107 u39 39) u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1762,Z5745,Z1762,Z1762⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7083,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4459,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1213 20),Z5266,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u45 Z2084 45),Z6210,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3067,Z7567,Z3067,Z3067⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4687,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1411,Z5500,Z1411,Z1411⟩,⟨(R u45 Z2337 45),Z6658,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3460,(R (R Z7769 u44 44) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u80 Z708 80),(R Z4844 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1553,(R (R Z5627 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2587 49),Z6889,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3741⟩,⟨⟨(R u20 Z1010 20),Z5133,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1822,(R (R Z5793 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u120 Z2885 120),Z7120,(R u120 Z2885 120),(R u120 Z2885 120)⟩,Z4155⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4522 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,Z5298,Z1307,Z1307⟩,⟨Z2182,Z6386,Z2182,Z2182⟩,⟨(R (R Z3205 u125 125) u128 128),Z7599,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4763 u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1446,Z5536,Z1446,Z1446⟩,⟨(R u45 Z2395 45),(R (R Z6741 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3533,(R (R Z7830 u44 44) u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4869 u72 72),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5667,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u120 Z2660 120),(R (R Z6952 u44 44) u108 108),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3854⟩,⟨⟨Z1118,(R (R Z5166 u39 39) u103 103),Z1118,Z1118⟩,⟨Z1857,(R (R Z5830 u39 39) u103 103),Z1857,Z1857⟩,⟨Z2962,(R (R Z7241 u44 44) u108 108),Z2962,Z2962⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4358,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1160,Z5224,Z1160,Z1160⟩,⟨Z1947,Z6030,Z1947,Z1947⟩,⟨Z2997,Z7492,Z2997,Z2997⟩⟩,⟨⟨Z255,Z4595,Z255,Z255⟩,⟨Z1356,Z5441,Z1356,Z1356⟩,⟨Z2241,Z6494,Z2241,Z2241⟩,⟨Z3327,Z7664,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z543 76),(R Z4804 u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1490 93),Z5572,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2509 113),Z6815,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3616⟩,⟨⟨(R u20 Z941 20),Z5070,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1735,Z5720,Z1735,Z1735⟩,⟨(R u120 Z2771 120),Z6995,(R u120 Z2771 120),(R u120 Z2771 120)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4411,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1197,Z5249,Z1197,Z1197⟩,⟨Z1975,Z6119,Z1975,Z1975⟩,⟨Z3041,Z7519,Z3041,Z3041⟩⟩,⟨⟨Z298,(R (R Z4639 u39 39) u103 103),Z298,Z298⟩,⟨Z1393,Z5474,Z1393,Z1393⟩,⟨(R u109 Z2322 109),Z6578,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3393,(R (R Z7716 u44 44) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4827 u72 72),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1510 29),Z5605,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2549 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3689⟩,⟨⟨(R u20 Z998 20),Z5112,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1789,Z5758,Z1789,Z1789⟩,⟨(R u127 (R u120 Z2822 120) 127),Z7095,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4482 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u120 Z1231 120),Z5272,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 Z2121 109),Z6258,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3087,Z7572,Z3087,Z3087⟩⟩,⟨⟨Z357,Z4703,Z357,Z357⟩,⟨Z1417,(R (R Z5513 u39 39) u103 103),Z1417,Z1417⟩,⟨(R u109 Z2357 109),Z6714,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,(R (R Z7778 u44 44) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R Z745 u16 16),(R Z4850 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),Z5638,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2603 113),Z6895,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3761⟩,⟨⟨(R u93 Z1076 93),Z5141,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5800,Z1830,Z1830⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R Z7138 u44 44) u108 108),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩,Z4170⟩⟩,⟨⟨⟨Z141,Z4527,Z141,Z141⟩,⟨Z1321,Z5310,Z1321,Z1321⟩,⟨(R Z2186 u108 108),Z6410,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3209 u125 125),(R (R Z7613 u44 44) u108 108),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z459,(R Z4770 u72 72),Z459,Z459⟩,⟨(R u76 Z1455 76),Z5542,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2421 109),(R (R Z6757 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3542⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4876 u39 39) u72 72) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1640 80),Z5677,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2678 u84 84),Z6960,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3868⟩,⟨⟨Z1127,Z5173,Z1127,Z1127⟩,⟨(R Z1866 u108 108),Z5845,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2976,Z7278,Z2976,Z2976⟩,(R (R Z4224 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4374,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1171,Z5229,Z1171,Z1171⟩,⟨Z1956,Z6054,Z1956,Z1956⟩,⟨Z3023,Z7498,Z3023,Z3023⟩⟩,⟨⟨Z267,Z4611,Z267,Z267⟩,⟨Z1360,Z5449,Z1360,Z1360⟩,⟨(R u45 Z2300 45),(R (R Z6506 u44 44) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3337,(R (R Z7670 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z548 76),(R Z4810 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1496 93),Z5579,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2513 113),(R (R Z6822 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩,⟨⟨(R Z984 u84 84),Z5093,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1751,(R (R Z5726 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u120 Z2775 120),(R (R Z7016 u44 44) u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩,(R Z4014 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4426,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1201,Z5255,Z1201,Z1201⟩,⟨Z2045,Z6138,Z2045,Z2045⟩,⟨Z3049,(R (R Z7539 u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨Z308,(R (R Z4644 u39 39) u103 103),Z308,Z308⟩,⟨Z1401,(R (R Z5482 u39 39) u103 103),Z1401,Z1401⟩,⟨Z2329,Z6606,Z2329,Z2329⟩,⟨Z3427,(R (R Z7741 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4833 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),Z5610,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2553 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3715⟩,⟨⟨(R u20 Z1002 20),Z5120,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1812 u103 103),(R (R Z5765 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2869 120),Z7102,(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4495,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,Z5282,Z1254,Z1254⟩,⟨Z2156,Z6350,Z2156,Z2156⟩,⟨(R (R Z3101 u108 108) u128 128),Z7580,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z365,(R Z4751 u72 72),Z365,Z365⟩,⟨(R u20 Z1424 20),Z5526,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2361 109),Z6723,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3501,(R (R Z7799 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z776,(R Z4856 u72 72),Z776,Z776⟩,⟨(R u93 Z1581 93),Z5650,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),Z6909,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3793⟩,⟨⟨Z1091,Z5148,Z1091,Z1091⟩,⟨(R Z1844 u44 44),Z5814,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2928 113),(R (R Z7154 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4182⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4547,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1328,Z5422,Z1328,Z1328⟩,⟨Z2209,Z6426,Z2209,Z2209⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7620,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4774 u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1470 29),Z5549,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u80 Z2470 80),Z6795,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3572⟩,⟨⟨Z883,(R (R (R Z4881 u39 39) u72 72) u103 103),Z883,Z883⟩,⟨(R Z1654 u128 128),(R (R Z5684 u39 39) u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2713 113),Z6971,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3877⟩,⟨⟨Z1140,Z5180,Z1140,Z1140⟩,⟨(R Z1870 u108 108),Z5958,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2984,(R (R Z7325 u44 44) u108 108),Z2984,Z2984⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4388,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1180,Z5236,Z1180,Z1180⟩,⟨Z1963,Z6070,Z1963,Z1963⟩,⟨(R u127 Z3030 127),(R (R Z7505 u44 44) u108 108),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z283,(R (R Z4622 u39 39) u103 103),Z283,Z283⟩,⟨Z1370,Z5457,Z1370,Z1370⟩,⟨(R u45 Z2312 45),(R (R Z6541 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3353,(R (R Z7690 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z564,(R Z4816 u72 72),Z564,Z564⟩,⟨(R u29 Z1502 29),Z5593,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),Z6829,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3644⟩,⟨⟨(R u20 Z990 20),Z5099,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1757,Z5733,Z1757,Z1757⟩,⟨Z2780,Z7024,Z2780,Z2780⟩,(R (R (R Z4020 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4440 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1206 20),(R (R Z5260 u39 39) u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u120 Z2068 120),Z6154,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u64 Z3057 64),(R (R Z7549 u44 44) u108 108),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z347 u72 72),Z4666,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1407,Z5489,Z1407,Z1407⟩,⟨(R u45 Z2333 45),(R (R Z6630 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3454,(R (R Z7750 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R Z692 u16 16),(R Z4839 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1534 93),Z5619,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2557 113),Z6869,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3724⟩,⟨⟨(R u20 Z1006 20),Z5125,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1817 u103 103),Z5781,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2876 120),Z7110,(R u120 Z2876 120),(R u120 Z2876 120)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4506,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1287 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,Z6366,Z2170,Z2170⟩,⟨Z3158,Z7585,Z3158,Z3158⟩⟩,⟨⟨(R Z374 u16 16),(R Z4758 u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1440,Z5532,Z1440,Z1440⟩,⟨(R u109 Z2365 109),Z6735,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3527,(R (R Z7820 u44 44) u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4861 u72 72),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1591 93),Z5656,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2617 113),Z6946,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3821⟩,⟨⟨Z1111,Z5159,Z1111,Z1111⟩,⟨Z1850,(R (R Z5823 u39 39) u103 103),Z1850,Z1850⟩,⟨(R Z2942 u125 125),Z7215,(R Z2942 u125 125),(R Z2942 u125 125)⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4558 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1335,Z5426,Z1335,Z1335⟩,⟨Z2229,Z6450,Z2229,Z2229⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7637,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4779 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1476 29),Z5556,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2491 49),Z6803,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3589⟩,⟨⟨Z927,(R Z4896 u72 72),Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5695,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2731 u125 125),Z6979,(R Z2731 u125 125),(R Z2731 u125 125)⟩,(R Z3978 u72 72)⟩,⟨⟨Z1145,Z5209,Z1145,Z1145⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨Z2988,(R (R Z7363 u44 44) u108 108),Z2988,Z2988⟩,Z4326⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27339 ok27339)
