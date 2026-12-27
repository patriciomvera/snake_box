import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s27752 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7379562399781945344016) (lf 90117) (lf 90117)) (node (lf 3825524745) (lf 7527136372163099492404) (lf 3825524745) (lf 3825524745)) (node (lf 46734412128261) (lf 8560226090190170095654) (lf 46734412128261) (lf 46734412128261)) (lf 1135037413930598572)) (node (node (lf 1155085) (lf 112160387203096) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 139651399532616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 114912724082885) (lf 9372058511608756486326)) (node (node (lf 97316511015053) (lf 9298113862040845713436) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702322573477) (lf 8707655911099364409352) (lf 134702322573477) (lf 134702322573477)) (lf 135804116066455) (lf 3244331)) (node (node (lf 118208171532423) (lf 100067101294636) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 129753378816036) (lf 516139) (lf 516139)) (lf 1925349) (lf 3277175))) (node (node (node (lf 1155205) (lf 9298113855443775946768) (lf 1155205) (lf 1155205)) (node (lf 3020251147) (lf 9372080995515052818484) (lf 3020251147) (lf 3020251147)) (node (lf 127008023060679) (lf 114361557975096) (lf 127008023060679) (lf 127008023060679)) (lf 16443662547)) (node (node (lf 95117487743109) (lf 6346391615862070296604) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458745999) (lf 138552693194836) (lf 131404458745999) (lf 131404458745999)) (lf 8707854109071898083468) (lf 1139544861982818492)) (node (node (lf 1466515) (lf 7527082316872943042590) (lf 1466515) (lf 1466515)) (node (lf 93696104730989123407855638) (lf 96766418878476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827019) (lf 3440961)) (node (node (lf 12416393367) (lf 116559775957036) (lf 12416393367) (lf 12416393367)) (node (lf 4094074909) (lf 108863999754296) (lf 4094074909) (lf 4094074909)) (lf 16443613413) (lf 3539327))) (node (node (node (lf 11208351879) (lf 9371648634557661675544) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416781) (lf 9298113876334496874550) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 129756331606096) (lf 44535120437257) (lf 44535120437257)) (lf 16443662517)) (node (node (lf 17043571204107) (lf 9371720694350722990108) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737416605713) (lf 139652339056726) (lf 35737416605713) (lf 35737416605713)) (lf 123159329734800) (lf 139654889996480)) (node (node (lf 12147990661) (lf 9371846796239801221150) (lf 12147990661) (lf 12147990661)) (node (lf 7010591510958326464662) (lf 1163278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16980386013) (lf 3277139)) (node (node (lf 122056462221454) (lf 7822239238048180518958) (lf 122056462221454) (lf 122056462221454)) (node (lf 4362592311) (lf 1949806) (lf 4362592311) (lf 4362592311)) (lf 16040911047) (lf 7084261372214724771856))) (node (node (node (lf 110511187435657) (lf 98966247473176) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577741) (lf 1572928) (lf 130304007577741) (lf 130304007577741)) (lf 1044949476249747592) (lf 69826975162423)) (node (node (lf 783713206245908614) (lf 7822284264148849655836) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16308936883) (lf 6125057697579801018376) (lf 16308936883) (lf 16308936883)) (lf 12544308438262509879364) (lf 3424537)) (node (node (lf 30238650327059) (lf 123155906297886) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362543129) (lf 96767089967126) (lf 4362543129) (lf 4362543129)) (lf 17114603743) (lf 3162467)) (node (node (lf 3691372583) (lf 117659421818926) (lf 3691372583) (lf 3691372583)) (node (lf 12819226783) (lf 107763145932836) (lf 12819226783) (lf 12819226783)) (lf 16040943787) (lf 95667175669776)))) (node (node (node (node (lf 1204357) (lf 9298023783451228373008) (lf 1204357) (lf 1204357)) (node (lf 3288637449) (lf 9371810779537410097204) (lf 3288637449) (lf 3288637449)) (node (lf 125907840344261) (lf 8707908129171172032550) (lf 125907840344261) (lf 125907840344261)) (lf 1957999)) (node (node (lf 42333143965709) (lf 117657945423896) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221931) (lf 138552156323916) (lf 131403519221931) (lf 131403519221931)) (lf 130305886871693) (lf 2007273)) (node (node (lf 97316510998665) (lf 9371909845535072895004) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622757) (lf 8707691939896383438856) (lf 12416622757) (lf 12416622757)) (lf 1108003719927611542) (lf 3359023)) (node (node (lf 7895918115861830975622) (lf 9371765739143089799212) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 108862791794726) (lf 1548467) (lf 1548467)) (lf 1990891) (lf 3375485))) (node (node (node (lf 1613957) (lf 139647641436176) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 9298023804341949300790) (lf 11611234443) (lf 11611234443)) (node (lf 117661167575174) (lf 135252279214136) (lf 117661167575174) (lf 117661167575174)) (lf 16309182643)) (node (node (lf 112711552868493) (lf 86871887822876) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651726) (lf 139652339056726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 53331750395921) (lf 17114783983)) (node (node (lf 10537345171) (lf 9371756724247253647390) (lf 10537345171) (lf 10537345171)) (node (lf 101717107957911) (lf 1146892) (lf 101717107957911) (lf 101717107957911)) (lf 6510321749) (lf 3547567)) (node (node (lf 1286173) (lf 138550008840236) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 129754720993336) (lf 8389107741) (lf 8389107741)) (lf 16443547813) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 86871619387416) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307651596) (lf 138550679928886) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 128106595147973) (lf 16980549813)) (node (node (lf 9961448974183116652550) (lf 9371729701549977747484) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 106114751783057) (lf 78074452492296) (lf 106114751783057) (lf 106114751783057)) (lf 5839167571) (lf 3326211)) (node (node (lf 810733705035399300) (lf 9298077834343338311710) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 9076653869361651826838) (lf 96766553096206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832803997) (lf 3424599)) (node (node (lf 1351717) (lf 7527136368864564609070) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 6494001601647080685604) (lf 4228309039) (lf 4228309039)) (lf 15503777959) (lf 9371657637358869921808))) (node (node (node (lf 900803497552822404) (lf 100065759117336) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707655931444491223180) (lf 9298113881832055013440) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15772262603) (lf 16577880279)) (node (node (lf 26939175854093) (lf 109961632350236) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089971177462849682) (lf 8707601867903835865096) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 16443416773) (lf 3440925)) (node (node (lf 100615582834835) (lf 139648580960286) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719513) (lf 108861718052886) (lf 106115288719513) (lf 106115288719513)) (lf 17114587295) (lf 3309923)) (node (node (lf 100067236438150) (lf 139649654702126) (lf 100067236438150) (lf 100067236438150)) (node (lf 11806208975238779568176) (lf 8707908128071660404772) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 68726792429645) (lf 9371729694952907980816)))) (node (node (node (node (lf 80273610948740) (lf 112159850332176) (lf 80273610948740) (lf 80273610948740)) (node (lf 7046733833) (lf 1474612) (lf 7046733833) (lf 7046733833)) (node (lf 117111747289221) (lf 8707691961886615994416) (lf 117111747289221) (lf 117111747289221)) (lf 140203773485231)) (node (node (lf 81000834017453136398098436) (lf 116558433779736) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015240155279) (lf 9298113888429124780108) (lf 105015240155279) (lf 105015240155279)) (lf 130306155323533) (lf 135256306679992)) (node (node (lf 792713258540826760) (lf 94568603549726) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16443154597) (lf 8560226073697495678984) (lf 16443154597) (lf 16443154597)) (lf 761939) (lf 3359031)) (node (node (lf 7896026205551422750854) (lf 9298023798844391161900) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 129753513033766) (lf 1466539) (lf 1466539)) (lf 7852630117) (lf 3473789))) (node (node (node (lf 1543626759) (lf 6715317487938654404632) (lf 1543626759) (lf 1543626759)) (node (lf 15771984011) (lf 112162400469046) (lf 15771984011) (lf 15771984011)) (node (lf 1646665) (lf 129755526299716) (lf 1646665) (lf 1646665)) (lf 68727329415221)) (node (node (lf 112711552966797) (lf 9371657643955939688476) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719405) (lf 2080894) (lf 3288719405) (lf 3288719405)) (lf 1513262256791027728) (lf 2089213)) (node (node (lf 14295474323) (lf 9297978755151535980574) (lf 14295474323) (lf 14295474323)) (node (lf 101717107859607) (lf 114358605185036) (lf 101717107859607) (lf 101717107859607)) (lf 6241820749) (lf 3162439)) (node (node (lf 1279072875734867980) (lf 7084360467899201519662) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12685058221) (lf 127556637229126) (lf 12685058221) (lf 12685058221)) (lf 7047274535) (lf 5829873768000938803216))) (node (node (node (lf 4899086345) (lf 7895981166252251250712) (lf 4899086345) (lf 4899086345)) (node (lf 130304007577771) (lf 112163071557696) (lf 130304007577771) (lf 130304007577771)) (lf 128106595147913) (lf 139104664461525)) (node (node (lf 96216999387271) (lf 9371756723147742019612) (lf 96216999387271) (lf 96216999387271)) (node (lf 864788446912544912) (lf 90169080578056) (lf 864788446912544912) (lf 864788446912544912)) (lf 16309199059) (lf 3547567)) (node (node (lf 954862087519223940) (lf 138549069316126) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 3825655861) (lf 130851414065166) (lf 3825655861) (lf 3825655861)) (lf 1826911) (lf 3318163)) (node (node (lf 99517413499013) (lf 9298023799943902789678) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341871) (lf 8707610890496253411364) (lf 8523341871) (lf 8523341871)) (lf 15638241481) (lf 7822194185559232315408))) (node (node (node (lf 1006739467) (lf 105563317338136) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 139650862661696) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 16577781975)) (node (node (lf 44533509398543) (lf 112160655638556) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325255864357) (lf 7674593206973476683784) (lf 64325255864357) (lf 64325255864357)) (lf 65426780905495) (lf 3359007)) (node (node (lf 118208171548823) (lf 8264925065921484406828) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526453) (lf 91270471270436) (lf 12953526453) (lf 12953526453)) (lf 1585320401457348688) (lf 3211631)) (node (node (lf 1035927981531652230) (lf 117659421818926) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1441187619047669808) (lf 8560081975002093977638) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 139104127639757) (lf 9371756716550672252944)))) (node (node (node (node (lf 9463472261) (lf 1179664) (lf 9463472261) (lf 9463472261)) (node (lf 7046897673) (lf 117659824472116) (lf 7046897673) (lf 7046897673)) (node (lf 1026937276696404100) (lf 127555160834096) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 131407344877742)) (node (node (lf 95118293049483) (lf 9371909843336049639448) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971431) (lf 139651667968076) (lf 131403384971431) (lf 131403384971431)) (lf 8117504253868195217548) (lf 1711436585126035516)) (node (node (lf 936845489248256136) (lf 95668115193886) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 65424767508503) (lf 78074720927756) (lf 65424767508503) (lf 65424767508503)) (lf 1827037) (lf 3506491)) (node (node (lf 153935386189846) (lf 117659287601196) (lf 153935386189846) (lf 153935386189846)) (node (lf 4362575917) (lf 127555160834096) (lf 4362575917) (lf 4362575917)) (lf 15906709733) (lf 3383707))) (node (node (node (lf 10134560903) (lf 7822122132363240767512) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 1490998) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874311) (lf 127556637229126) (lf 57729796874311) (lf 57729796874311)) (lf 13724936101522781798452)) (node (node (lf 7527046286980976582794) (lf 94568469331996) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719377) (lf 138552693194836) (lf 3288719377) (lf 3288719377)) (lf 123709085556881) (lf 2072801)) (node (node (lf 14295474329) (lf 105563719991326) (lf 14295474329) (lf 14295474329)) (node (lf 135801968418967) (lf 90169483231246) (lf 135801968418967) (lf 135801968418967)) (lf 6241755165) (lf 3457357)) (node (node (lf 1288081174635470870) (lf 9371756733043346669614) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 16980091053) (lf 129756331606096) (lf 16980091053) (lf 16980091053)) (lf 16577798375) (lf 85771570872336))) (node (node (node (lf 110511187370119) (lf 7822203197156533583896) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390243469) (lf 9371864829330008408128) (lf 97318390243469) (lf 97318390243469)) (lf 128107132035209) (lf 2023543)) (node (node (lf 6420178585566483398790) (lf 9297978754052024352796) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 107761266884616) (lf 3691421747) (lf 3691421747)) (lf 1089988771796639890) (lf 3457297)) (node (node (lf 30238247673875) (lf 9371900839435329765406) (lf 30238247673875) (lf 30238247673875)) (node (lf 3825655833) (lf 114359276273686) (lf 3825655833) (lf 3825655833)) (lf 8523604055) (lf 3473761)) (node (node (lf 125355869642884) (lf 112161863598126) (lf 125355869642884) (lf 125355869642884)) (node (lf 12953575583) (lf 8707655926492527198244) (lf 12953575583) (lf 12953575583)) (lf 16040960235) (lf 6641611572038928285712))) (node (node (node (lf 13624254603) (lf 109961363914776) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060943) (lf 1638472) (lf 61026184060943) (lf 61026184060943)) (lf 44535388872717) (lf 140204310421687)) (node (node (lf 44533509398537) (lf 1277980) (lf 44533509398537) (lf 44533509398537)) (node (lf 11363716799950966136868) (lf 6789194527430081380360) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 118211661586583) (lf 3490079)) (node (node (lf 100615985488019) (lf 98967589650476) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 108862657576996) (lf 516157) (lf 516157)) (lf 15101305041) (lf 3178869)) (node (node (lf 7046750245) (lf 7084369478396991160372) (lf 7046750245) (lf 7046750245)) (node (lf 869299194305118384) (lf 8560118003799113007142) (lf 869299194305118384) (lf 869299194305118384)) (lf 139104127590573) (lf 7822239221555506102288))))) (node (node (node (node (node (lf 1161938600137375748) (lf 105562780467216) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7046897703) (lf 105565196386356) (lf 7046897703) (lf 7046897703)) (node (lf 11953940561512800755716) (lf 127554489745446) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1067481769849749676)) (node (node (lf 24740152582155) (lf 9298077831044803428376) (lf 24740152582155) (lf 24740152582155)) (node (lf 91277957943850287122169870) (lf 9372081006510169096264) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 114912724082829) (lf 2023669)) (node (node (lf 97316511015049) (lf 9371900838335818137628) (lf 97316511015049) (lf 97316511015049)) (node (lf 16443154611) (lf 7231952413996934955016) (lf 16443154611) (lf 16443154611)) (lf 1108007568553951430) (lf 3375405)) (node (node (lf 118209782210711) (lf 7822239236948668891180) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 96768163708966) (lf 417835) (lf 417835)) (lf 1990885) (lf 3449251))) (node (node (node (lf 11074117765) (lf 9371900831738748370960) (lf 11074117765) (lf 11074117765)) (node (lf 7181017131) (lf 105565330604086) (lf 7181017131) (lf 7181017131)) (node (lf 118210990497927) (lf 8560226100085774745656) (lf 118210990497927) (lf 118210990497927)) (lf 16443662515)) (node (node (lf 112709673787525) (lf 6715326497336932417564) (lf 112709673787525) (lf 112709673787525)) (node (lf 7010555477762724118670) (lf 139652204838996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1712209) (lf 1720444884563640414)) (node (node (lf 1728659) (lf 98966650126366) (lf 1728659) (lf 1728659)) (node (lf 93696104703966975552176150) (lf 101164465455116) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1728715) (lf 3473729)) (node (node (lf 101715094462601) (lf 9298113870836938735660) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107765) (lf 114361557975096) (lf 8389107765) (lf 8389107765)) (lf 15906676933) (lf 5756068777307456864272))) (node (node (node (lf 13355835527) (lf 6346391613663047041048) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 9371900852629469298742) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 135253889826896) (lf 57729259970569) (lf 57729259970569)) (lf 139104664576181)) (node (node (lf 25840603766799) (lf 7527055294175667142684) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362477585) (lf 9372081014206750490710) (lf 4362477585) (lf 4362477585)) (lf 123159329702032) (lf 3187075)) (node (node (lf 14295474309) (lf 112160789856286) (lf 14295474309) (lf 14295474309)) (node (lf 9076653869361651925158) (lf 127552879132686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101304989) (lf 3391829)) (node (node (lf 122058542669974) (lf 100067235512366) (lf 122058542669974) (lf 122058542669974)) (node (lf 4362592303) (lf 1998964) (lf 4362592303) (lf 4362592303)) (lf 16040911015) (lf 86871082516496))) (node (node (node (lf 684626317392527492) (lf 98966247473176) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130303739076749) (lf 138551351017536) (lf 130303739076749) (lf 130303739076749)) (lf 1044949476249731208) (lf 69826975031351)) (node (node (lf 783713206178758790) (lf 105563585773596) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282388627) (lf 6493992579054663139336) (lf 12282388627) (lf 12282388627)) (lf 14295916741) (lf 3490073)) (node (node (lf 47830836371475) (lf 9298167906335885885470) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288719541) (lf 101165136543766) (lf 106115288719541) (lf 106115288719541)) (lf 15101321375) (lf 3195235)) (node (node (lf 10847144912193109417990) (lf 123156980039726) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 17114325167) (lf 108862657576996) (lf 17114325167) (lf 17114325167)) (lf 1071986469458493610) (lf 8264925050528321617936)))) (node (node (node (node (lf 1138823) (lf 9371810759746200797200) (lf 1138823) (lf 1138823)) (node (lf 7046832165) (lf 112162266251316) (lf 7046832165) (lf 7046832165)) (node (lf 112713432342661) (lf 7231952435987167510576) (lf 112713432342661) (lf 112713432342661)) (lf 69826438324271)) (node (node (lf 42334217707533) (lf 1245208) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015240155303) (lf 139651667968076) (lf 105015240155303) (lf 105015240155303)) (lf 130306155323589) (lf 2007225)) (node (node (lf 114908697043081) (lf 138548935098396) (lf 114908697043081) (lf 114908697043081)) (node (lf 16443187381) (lf 107761266884616) (lf 16443187381) (lf 16443187381)) (lf 1108007568553853078) (lf 3457327)) (node (node (lf 7896026205551489900690) (lf 105564659515436) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548459) (lf 114360350015526) (lf 1548459) (lf 1548459)) (lf 133056612319460) (lf 3391869))) (node (node (node (lf 13221798021) (lf 9372080975723843518480) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 9371810780636921724982) (lf 15772000427) (lf 15772000427)) (node (lf 126457260597382) (lf 108864805060676) (lf 126457260597382) (lf 126457260597382)) (lf 1108019665060905138)) (node (node (lf 95118293049477) (lf 7822131141761518780444) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715618958) (lf 1835104) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 53331750363153) (lf 17114718431)) (node (node (lf 12147957907) (lf 7084369466302363254814) (lf 12147957907) (lf 12147957907)) (node (lf 135802102669491) (lf 127552744914956) (lf 135802102669491) (lf 135802102669491)) (lf 6510321741) (lf 3178821)) (node (node (lf 156134677913612) (lf 139649520484396) (lf 156134677913612) (lf 156134677913612)) (node (lf 12953559221) (lf 1605700) (lf 12953559221) (lf 12953559221)) (lf 15369543845) (lf 7822104113566684741648))) (node (node (node (lf 1122313) (lf 9371657641756916432920) (lf 1122313) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 139650191573046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 110514274869385) (lf 16443547861)) (node (node (lf 87420906365067) (lf 98966515908636) (lf 87420906365067) (lf 87420906365067)) (node (lf 106114751766673) (lf 78074452492296) (lf 106114751766673) (lf 106114751766673)) (lf 5704933395) (lf 3416479)) (node (node (lf 954848893111255172) (lf 116558836432926) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 9076653868811560468630) (lf 101164599672846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16980353229) (lf 3490135)) (node (node (lf 3557138469) (lf 105564793733166) (lf 3557138469) (lf 3557138469)) (node (lf 4228309023) (lf 6789149506826970382372) (lf 4228309023) (lf 4228309023)) (lf 9076870068535266164902) (lf 6420241635954756255760))) (node (node (node (lf 900803498022609030) (lf 7822239225953552613400) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707709976289488486540) (lf 9371900858127027437632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 13758980235) (lf 16577880247)) (node (node (lf 44531361898509) (lf 109961632350236) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 6494001586253917896712) (lf 1482805) (lf 1482805)) (lf 1098999269653364932) (lf 3473693)) (node (node (lf 118207768879251) (lf 9372080983420424912926) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526455) (lf 114359276273686) (lf 12953526455) (lf 12953526455)) (lf 1843297) (lf 3342691)) (node (node (lf 126456052433063) (lf 116559910174766) (lf 126456052433063) (lf 126456052433063)) (node (lf 11806208975238779568176) (lf 6789194543922755797030) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 68726792429613) (lf 7084360451406527102992)))) (node (node (node (node (lf 4630585349) (lf 116557896908816) (lf 4630585349) (lf 4630585349)) (node (lf 3825606665) (lf 138550545711156) (lf 3825606665) (lf 3825606665)) (node (lf 1026937276964864197) (lf 107763951239216) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 140203773452463)) (node (node (lf 86321394720907) (lf 9298113859841822457880) (lf 86321394720907) (lf 86321394720907)) (node (lf 131404458762415) (lf 9371900864724097204300) (lf 131404458762415) (lf 131404458762415)) (lf 130306960629957) (lf 2072701)) (node (node (lf 936828446616682632) (lf 94568603549726) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424759972) (lf 127552476479496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 778323) (lf 3424567)) (node (node (lf 1253401) (lf 9371810775139363586092) (lf 1253401) (lf 1253401)) (node (lf 104466222563498) (lf 101166881374256) (lf 104466222563498) (lf 104466222563498)) (lf 7315693637) (lf 3506557))) (node (node (node (lf 4764852231) (lf 7084252369413516525592) (lf 4764852231) (lf 4764852231)) (node (lf 1053937981860438154) (lf 9298077847537477845046) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535120453701) (lf 130855037943876) (lf 44535120453701) (lf 44535120453701)) (lf 68727329300565)) (node (node (lf 6346382602072256233604) (lf 6420241642551826022428) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 139654889193596) (lf 35737416622125) (lf 35737416622125)) (lf 12396644407632368042000) (lf 17114833121)) (node (node (lf 14295670931) (lf 9371765731446508404766) (lf 14295670931) (lf 14295670931)) (node (lf 135802102669479) (lf 129751768203276) (lf 135802102669479) (lf 135802102669479)) (lf 8389369941) (lf 3293511)) (node (node (lf 1279072875734867980) (lf 98967723868206) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12685058205) (lf 129755660517446) (lf 12685058205) (lf 12685058205)) (lf 7986864231) (lf 6715317483540607893520))) (node (node (node (lf 4899151881) (lf 94568200896536) (lf 4899151881) (lf 4899151881)) (node (lf 95119232770189) (lf 7822338327135587500096) (lf 95119232770189) (lf 95119232770189)) (lf 128107132035269) (lf 139104664461493)) (node (node (lf 96217938927759) (lf 7084369465202851627036) (lf 96217938927759) (lf 96217938927759)) (node (lf 105564995960976) (lf 91268592222216) (lf 105564995960976) (lf 105564995960976)) (lf 16309215443) (lf 3195149)) (node (node (lf 954862087519273092) (lf 139648580960286) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 31339772813337) (lf 135249460641806) (lf 31339772813337) (lf 31339772813337)) (lf 6510338135) (lf 3375457)) (node (node (lf 125906229502117) (lf 9371810776238875213870) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 6789194542823244169252) (lf 8523341855) (lf 8523341855)) (lf 128108541542600) (lf 94567664025616))) (node (node (node (lf 5033287691) (lf 105563317338136) (lf 5033287691) (lf 5033287691)) (node (lf 26941189349391) (lf 9372081002112122585152) (lf 26941189349391) (lf 26941189349391)) (lf 42336231399437) (lf 16577781943)) (node (node (lf 26939175837705) (lf 9371864809538799108124) (lf 26939175837705) (lf 26939175837705)) (node (lf 11363464596172608782372) (lf 91268592222216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12617996332616565440534) (lf 3408159)) (node (node (lf 100615582834823) (lf 95669054717996) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622745) (lf 96768029491236) (lf 12416622745) (lf 12416622745)) (lf 193520556818512) (lf 3285391)) (node (node (lf 3288653861) (lf 138550143057966) (lf 3288653861) (lf 3288653861)) (node (lf 1441187618913452080) (lf 7231952430489609371686) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 139104127639725) (lf 7084369458605781860368)))) (node (node (node (node (lf 1122437) (lf 138548129792016) (lf 1122437) (lf 1122437)) (node (lf 10920940896786848202788) (lf 9371909858729212428340) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1026937276964839556) (lf 135251742343216) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 139654017663150)) (node (node (lf 112710479093899) (lf 138548666662936) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384971407) (lf 117661971955796) (lf 131403384971407) (lf 131403384971407)) (lf 8707800064226900869260) (lf 14020088509751603462204)) (node (node (lf 936845489248239752) (lf 95668115193886) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 65424633258007) (lf 78074720927756) (lf 65424633258007) (lf 65424633258007)) (lf 1810643) (lf 3350935)) (node (node (lf 1261038683667218440) (lf 1409068) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362575901) (lf 129754184122416) (lf 4362575901) (lf 4362575901)) (lf 16443580645) (lf 3408255))) (node (node (node (lf 11208302727) (lf 7895909108658213191704) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964941) (lf 138550679928886) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120453641) (lf 129755660517446) (lf 44535120453641) (lf 44535120453641)) (lf 13724904574675183108148)) (node (node (lf 7527046286980775231620) (lf 7822194192156302082076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416622097) (lf 139652204838996) (lf 35737416622097) (lf 35737416622097)) (lf 123709085524113) (lf 2072769)) (node (node (lf 12147957893) (lf 9298023791147809767454) (lf 12147957893) (lf 12147957893)) (node (lf 105015642742935) (lf 91268994875406) (lf 105015642742935) (lf 105015642742935)) (lf 8389369885) (lf 3178833)) (node (node (lf 1288081174635470862) (lf 7084369475098456277038) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 16980091037) (lf 130855843250256) (lf 16980091037) (lf 16980091037)) (lf 15638257863) (lf 9297861653864642740240))) (node (node (node (lf 84122371432581) (lf 95667712540696) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304007577765) (lf 116561118134336) (lf 130304007577765) (lf 130304007577765)) (lf 1044949476249747652) (lf 69826975260759)) (node (node (lf 711647915559436422) (lf 9371765730346996776988) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3691405331) (lf 114358336749576) (lf 3691405331) (lf 3691405331)) (lf 1744981) (lf 3490065)) (node (node (lf 30238650343447) (lf 117658348077086) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543157) (lf 1228822) (lf 4362543157) (lf 4362543157)) (lf 6376054815) (lf 3490145)) (node (node (lf 125356406513796) (lf 112161863598126) (lf 125356406513796) (lf 125356406513796)) (node (lf 12819292335) (lf 101166076067876) (lf 12819292335) (lf 12819292335)) (lf 15906726091) (lf 6715398548333900709904))) (node (node (node (lf 11476787339) (lf 112160387203096) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810447) (lf 139651399532616) (lf 61026049810447) (lf 61026049810447)) (lf 59928820162573) (lf 140204310323415)) (node (node (lf 10035389090457605750796) (lf 138548935098396) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973740197) (lf 7231916385199915925512) (lf 101716973740197) (lf 101716973740197)) (lf 135804116164759) (lf 3522847)) (node (node (lf 118208171532435) (lf 98967589650476) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 114360215797796) (lf 499763) (lf 499763)) (lf 123709958095056) (lf 3309941)) (node (node (lf 3825606695) (lf 100067638165556) (lf 3825606695) (lf 3825606695)) (node (lf 1613893) (lf 8707691956389057855526) (lf 1613893) (lf 1613893)) (lf 130307497500845) (lf 100065222246416))))) (node (node (node (node (node (lf 1106053) (lf 7822284257551779889168) (lf 1106053) (lf 1106053)) (node (lf 7046750217) (lf 8265006135112823734324) (lf 7046750217) (lf 7046750217)) (node (lf 11953940565910847266820) (lf 130853024677926) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1135037413930401964)) (node (node (lf 24740152582149) (lf 9371864807339775852568) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318524510375) (lf 116561923440716) (lf 97318524510375) (lf 97318524510375)) (lf 130305886871749) (lf 2023657)) (node (node (lf 114908697059465) (lf 117658213859356) (lf 114908697059465) (lf 114908697059465)) (node (lf 103916265447589) (lf 101164197019656) (lf 103916265447589) (lf 103916265447589)) (lf 999917328870719638) (lf 3391789)) (node (node (lf 118209782145159) (lf 100067101294636) (lf 118209782145159) (lf 118209782145159)) (node (lf 1414164371881738282) (lf 101166210285606) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1925351) (lf 3187075))) (node (node (node (lf 13221601413) (lf 9298167898639304491024) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783114616842) (lf 7822284278442500816950) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 127008023044231) (lf 127555697705016) (lf 127008023044231) (lf 127008023044231)) (lf 16577880275)) (node (node (lf 95118293082253) (lf 7084261378811794538524) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715651750) (lf 1753174) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 53331750395977) (lf 1720444884563509310)) (node (node (lf 12013723795) (lf 98966650126366) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 108861046964236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 122060556353738) (lf 3506497)) (node (node (lf 12416393353) (lf 117659287601196) (lf 12416393353) (lf 12416393353)) (node (lf 4094009373) (lf 1507384) (lf 4094009373) (lf 4094009373)) (lf 15906676901) (lf 6346364587667236257808))) (node (node (node (lf 11208417415) (lf 7084261376612771282968) (lf 11208417415) (lf 11208417415)) (node (lf 90671650296583557193433100) (lf 117659958689846) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874249) (lf 129757942218856) (lf 57729796874249) (lf 57729796874249)) (lf 16980549861)) (node (node (lf 25840603750411) (lf 95667980976156) (lf 25840603750411) (lf 25840603750411)) (node (lf 106114751783085) (lf 139654889193596) (lf 106114751783085) (lf 106114751783085)) (lf 1008921229187940496) (lf 3293443)) (node (node (lf 14295670941) (lf 7822338308443889827870) (lf 14295670941) (lf 14295670941)) (node (lf 9076653869361651925142) (lf 91268994875406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832804045) (lf 3424597)) (node (node (lf 122058542669966) (lf 9297978763947629002798) (lf 122058542669966) (lf 122058542669966)) (node (lf 4362592287) (lf 2015350) (lf 4362592287) (lf 4362592287)) (lf 16577781959) (lf 86871082516496))) (node (node (node (lf 7379382255801213173892) (lf 9371756720948718764056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6936768500368374268044) (lf 139650862661696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1663051) (lf 13798700558169410289718)) (node (node (lf 1187857) (lf 9298023790048298139676) (lf 1187857) (lf 1187857)) (node (lf 16308953267) (lf 6789140484234552836104) (lf 16308953267) (lf 16308953267)) (lf 16443416787) (lf 3375389)) (node (node (lf 47832447049751) (lf 9371954882630858309662) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974297) (lf 8707691947592964833302) (lf 101717107974297) (lf 101717107974297)) (lf 17114587351) (lf 3228003)) (node (node (lf 100617059360903) (lf 1425454) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325151) (lf 127554355527716) (lf 17114325151) (lf 17114325151)) (lf 1941613) (lf 95667175669776)))) (node (node (node (node (lf 1204359) (lf 109960827043856) (lf 1204359) (lf 1204359)) (node (lf 3825508361) (lf 112162266251316) (lf 3825508361) (lf 3825508361)) (node (lf 117111478853765) (lf 101166881374256) (lf 117111478853765) (lf 117111478853765)) (lf 69826438291503)) (node (node (lf 42334217805837) (lf 138548666662936) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 7896161338824648720460) (lf 97318524477583) (lf 97318524477583)) (lf 114912724033677) (lf 16443580601)) (node (node (lf 114910844559501) (lf 139648446742556) (lf 114910844559501) (lf 114910844559501)) (node (lf 12685058213) (lf 108860778528776) (lf 12685058213) (lf 12685058213)) (lf 9076798001593970114710) (lf 3391797)) (node (node (lf 7896026202252887867526) (lf 7822284272944942678060) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564851) (lf 1359910) (lf 1564851) (lf 1564851)) (lf 1876069) (lf 3416479))) (node (node (node (lf 1105927) (lf 6346382606463792283672) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 109963377180726) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575462789254) (lf 114362363281476) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2007157)) (node (node (lf 112710479093893) (lf 86871887822876) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 139653010145376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1513262256791060552) (lf 17114718399)) (node (node (lf 14295441555) (lf 100066161770526) (lf 14295441555) (lf 14295441555)) (node (lf 105015777091751) (lf 129751768203276) (lf 105015777091751) (lf 105015777091751)) (lf 8389402717) (lf 3227973)) (node (node (lf 156136825397260) (lf 9372080991117006307372) (lf 156136825397260) (lf 156136825397260)) (node (lf 12953559213) (lf 127556503011396) (lf 12953559213) (lf 12953559213)) (lf 9003074085041038983332) (lf 83572547584016))) (node (node (node (lf 1677860873) (lf 7527046284777389129752) (lf 1677860873) (lf 1677860873)) (node (lf 97318390292645) (lf 9372080996614564446262) (lf 97318390292645) (lf 97318390292645)) (lf 128107132035271) (lf 16443547829)) (node (node (lf 96216999387275) (lf 98966515908636) (lf 96216999387275) (lf 96216999387275)) (node (lf 864788446912544912) (lf 82472499068936) (lf 864788446912544912) (lf 864788446912544912)) (lf 12470512451469814947858) (lf 3449251)) (node (node (lf 954862087519273106) (lf 117658348077086) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1515577) (lf 108861181181966) (lf 1515577) (lf 1515577)) (lf 14832738461) (lf 3359067)) (node (node (lf 29140078338053) (lf 7822284274044454305838) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341879) (lf 91270471270436) (lf 8523341879) (lf 8523341879)) (lf 1908841) (lf 7084324422609508073488))) (node (node (node (lf 900803498022609028) (lf 100065759117336) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707709974640019669132) (lf 117660629778496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15772246155) (lf 17114783959)) (node (node (lf 26939175854089) (lf 112160655638556) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864371) (lf 6789149491433807593480) (lf 64325255864371) (lf 64325255864371)) (lf 1761367) (lf 3490077)) (node (node (lf 87421443301511) (lf 7084333445201925619756) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639129) (lf 129752439291926) (lf 12416639129) (lf 12416639129)) (lf 1585320401457348688) (lf 3195245)) (node (node (lf 126455515504774) (lf 9298113871936450363438) (lf 126455515504774) (lf 126455515504774)) (node (lf 1441187619047702584) (lf 7231916401692590342182) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 68726792233005) (lf 98965710602256)))) (node (node (node (node (lf 4630618117) (lf 117657408552976) (lf 4630618117) (lf 4630618117)) (node (lf 7046897713) (lf 139650057355316) (lf 7046897713) (lf 7046897713)) (node (lf 954875284611965060) (lf 108863462883376) (lf 954875284611965060) (lf 954875284611965060)) (lf 139654017663206)) (node (node (lf 95117487743115) (lf 9371900836136794882072) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403519221903) (lf 117661435084876) (lf 131403519221903) (lf 131403519221903)) (lf 130305886822541) (lf 1711436585663037500)) (node (node (lf 7674638247921714299016) (lf 9297933719155262193694) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1499191) (lf 129751499767816) (lf 1499191) (lf 1499191)) (lf 778315) (lf 3359035)) (node (node (lf 31337759301641) (lf 112161729380396) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 114361021104176) (lf 1548349) (lf 1548349)) (lf 7852564549) (lf 3539325))) (node (node (node (lf 4764917767) (lf 7526974227183351070744) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 135253084520516) (lf 57729259987013) (lf 57729259987013)) (lf 68727329300533)) (node (node (lf 7526974222789667537028) (lf 6641602571436743295004) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941189365777) (lf 9371909876321398472788) (lf 26941189365777) (lf 26941189365777)) (lf 123709085556937) (lf 2089185)) (node (node (lf 10537345157) (lf 7527136360068471586846) (lf 10537345157) (lf 10537345157)) (node (lf 100617327796375) (lf 82472901722126) (lf 100617327796375) (lf 100617327796375)) (lf 6241820701) (lf 3244363)) (node (node (lf 12684861581) (lf 98967723868206) (lf 12684861581) (lf 12684861581)) (node (lf 16980091061) (lf 1704016) (lf 16980091061) (lf 16980091061)) (lf 7449927751) (lf 7084252365015470014480))) (node (node (node (lf 84122371432583) (lf 9297933715856727310360) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739125901) (lf 112163071557696) (lf 130303739125901) (lf 130303739125901)) (lf 114912455598217) (lf 139104664330421)) (node (node (lf 96217938911371) (lf 100066027552796) (lf 96217938911371) (lf 96217938911371)) (node (lf 105564995944592) (lf 96766150443016) (lf 105564995944592) (lf 105564995944592)) (lf 14430134419) (lf 3211535)) (node (node (lf 1237015) (lf 116558836432926) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 96767089967126) (lf 4362543159) (lf 4362543159)) (lf 8523620447) (lf 3408225)) (node (node (lf 98967590576260) (lf 8265042160611307880494) (lf 98967590576260) (lf 98967590576260)) (node (lf 12953575607) (lf 96768029491236) (lf 12953575607) (lf 12953575607)) (lf 7449976939) (lf 9297933711458680799248))) (node (node (node (lf 9597722763) (lf 9298023787849274884120) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 112163608428616) (lf 26941189316623) (lf 26941189316623)) (lf 59928551710733) (lf 16577650871)) (node (node (lf 44531361882121) (lf 116558702215196) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337380) (lf 8560036922513145774088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 12618104422856248672278) (lf 3440927)) (node (node (lf 118207768879239) (lf 9297942734051098345516) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526425) (lf 101166076067876) (lf 12953526425) (lf 12953526425)) (lf 193520556802128) (lf 3309935)) (node (node (lf 3825524773) (lf 139649654702126) (lf 3825524773) (lf 3825524773)) (node (lf 12953575601) (lf 7305739406784581795878) (lf 12953575601) (lf 12953575601)) (lf 130307900154029) (lf 7379517363785671557136)))) (node (node (node (node (lf 11074084997) (lf 139647641436176) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 138550545711156) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 107764488110136) (lf 1630279) (lf 1630279)) (lf 139654017630382)) (node (node (lf 112711552835723) (lf 139648178307096) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105872015) (lf 123159530176596) (lf 105015105872015) (lf 105015105872015)) (lf 8707854109071898132620) (lf 16980549869)) (node (node (lf 1234031381231878163) (lf 9371729702649489375262) (lf 1234031381231878163) (lf 1234031381231878163)) (node (lf 65424633159703) (lf 82472767504396) (lf 65424633159703) (lf 65424633159703)) (lf 1810635) (lf 3375425)) (node (node (lf 153935386189832) (lf 138550008840236) (lf 153935386189832) (lf 153935386189832)) (node (lf 8389140541) (lf 130853695766576) (lf 8389140541) (lf 8389140541)) (lf 15638241477) (lf 3441023))) (node (node (node (lf 13355786375) (lf 85772107743256) (lf 13355786375) (lf 13355786375)) (node (lf 26941055082509) (lf 139650191573046) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 134153707094086) (lf 57729259986953) (lf 57729259986953)) (lf 16980549875)) (node (node (lf 7527046286980976582788) (lf 94568469331996) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4362477613) (lf 9372081013107238862932) (lf 4362477613) (lf 4362477613)) (lf 123159329734856) (lf 16980385985)) (node (node (lf 14295441541) (lf 9371810767442782191646) (lf 14295441541) (lf 14295441541)) (node (lf 135802505322663) (lf 96766553096206) (lf 135802505322663) (lf 135802505322663)) (lf 15101305045) (lf 3211601)) (node (node (lf 10551960982613777367054) (lf 7527091332868290822190) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9298023808193998979228) (lf 1900648) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15638257831) (lf 9371648630159615164432))) (node (node (node (lf 110510650499205) (lf 9297942723055982067736) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915728511117) (lf 117660629778496) (lf 103915728511117) (lf 103915728511117)) (lf 936859236700815496) (lf 69826975260727)) (node (node (lf 783705509597364358) (lf 7527136358968959959068) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282405043) (lf 1114120) (lf 12282405043) (lf 12282405043)) (lf 1531274456545771588) (lf 3522833)) (node (node (lf 47830836387863) (lf 9298122870339612098590) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542169) (lf 90170020102166) (lf 35737953542169) (lf 35737953542169)) (lf 8523603999) (lf 3514795)) (node (node (lf 1026919682631049348) (lf 9298077843139431333934) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819292319) (lf 8560118002699601379364) (lf 12819292319) (lf 12819292319)) (lf 15906726059) (lf 7084333429808762830864))) (node (node (node (lf 13624270987) (lf 7822338305145354944536) (lf 13624270987) (lf 13624270987)) (node (lf 61026049777679) (lf 116561655005256) (lf 61026049777679) (lf 61026049777679)) (lf 59928551661581) (lf 140204310323383)) (node (node (lf 10035389090457605734408) (lf 139648446742556) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12416622771) (lf 96766150443016) (lf 12416622771) (lf 12416622771)) (lf 135804653068487) (lf 3162407)) (node (node (lf 118209782145171) (lf 9297969755648862617644) (lf 118209782145171) (lf 118209782145171)) (node (lf 499755) (lf 1343524) (lf 499755) (lf 499755)) (lf 1594336947366314084) (lf 3211639)) (node (node (lf 3288653833) (lf 100067638165556) (lf 3288653833) (lf 3288653833)) (node (lf 46734412161093) (lf 107763280150566) (lf 46734412161093) (lf 46734412161093)) (lf 139104127393965) (lf 9297978747454954586128))))) (node (node (node (node (node (lf 1138821) (lf 105562780467216) (lf 1138821) (lf 1138821)) (node (lf 3825606693) (lf 105565196386356) (lf 3825606693) (lf 3825606693)) (node (lf 117111747322053) (lf 135251071254566) (lf 117111747322053) (lf 117111747322053)) (lf 1135037413527748780)) (node (node (lf 24740957921293) (lf 116558433779736) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510351) (lf 1671244) (lf 97318524510351) (lf 97318524510351)) (lf 112713566560397) (lf 2023609)) (node (node (lf 114910844559503) (lf 9298122869240100470812) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685090997) (lf 8560117987306438590472) (lf 12685090997) (lf 12685090997)) (lf 1108007568553951382) (lf 3457325)) (node (node (lf 6715326495144419672198) (lf 9297978762848117375020) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564861) (lf 107763280150566) (lf 1564861) (lf 1564861)) (lf 1990887) (lf 3219847))) (node (node (node (lf 1351813) (lf 138548129792016) (lf 1351813) (lf 1351813)) (node (lf 11745468587) (lf 105565330604086) (lf 11745468587) (lf 11745468587)) (node (lf 126458200129735) (lf 134152767569976) (lf 126458200129735) (lf 126458200129735)) (lf 16577880243)) (node (node (lf 112710479126669) (lf 7526983236581629083676) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781442908838841073806) (lf 138552827412566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 44535388905489) (lf 1720444884026638398)) (node (node (lf 14161207443) (lf 9297969747952281223198) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 114358605185036) (lf 101717107957927) (lf 101717107957927)) (lf 1810525) (lf 3522881)) (node (node (lf 101165338640520) (lf 9298122878036193493036) (lf 101165338640520) (lf 101165338640520)) (node (lf 8389107757) (lf 127555697705016) (lf 8389107757) (lf 8389107757)) (lf 16443547845) (lf 7526956208386795044880))) (node (node (node (lf 13355901063) (lf 7822131139562495524888) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238059478307651620) (lf 9371909859828724056118) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455614661) (lf 135256305746036) (lf 114912455614661) (lf 114912455614661)) (lf 16980549845)) (node (node (lf 25840603750407) (lf 95667980976156) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318524526737) (lf 76974940848136) (lf 97318524526737) (lf 97318524526737)) (lf 1728595) (lf 3318163)) (node (node (lf 14295670917) (lf 112160789856286) (lf 14295670917) (lf 14295670917)) (node (lf 9076626847213796245654) (lf 8560036925811680657422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16980353237) (lf 3359063)) (node (node (lf 999903581552427150) (lf 9371765740242601426990) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523358271) (lf 129757942218856) (lf 8523358271) (lf 8523358271)) (lf 16577781927) (lf 9297870661063897497616))) (node (node (node (lf 900799099506311300) (lf 7084369463003828371480) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 116561118134336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1486246156249423882) (lf 17114783987)) (node (node (lf 9346855575561) (lf 9371810766343270563868) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308920467) (lf 90169080578056) (lf 16308920467) (lf 16308920467)) (lf 14832804037) (lf 3391773)) (node (node (lf 87421443301523) (lf 138549069316126) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639157) (lf 107762206408726) (lf 12416639157) (lf 12416639157)) (lf 14967038111) (lf 3260771)) (node (node (lf 127005875364007) (lf 138550143057966) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 135250937036836) (lf 1581121) (lf 1581121)) (lf 68726792478797) (lf 9297942718657935556624)))) (node (node (node (node (lf 1204363) (lf 7822338300747308433424) (lf 1204363) (lf 1204363)) (node (lf 7046897701) (lf 9298077846437966217268) (lf 7046897701) (lf 7046897701)) (node (lf 125908377247941) (lf 8560118009296671146032) (lf 125908377247941) (lf 125908377247941)) (lf 1648378493627318318)) (node (node (lf 81000834017453136398098442) (lf 139648178307096) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 131403519221927) (lf 116561923440716) (lf 131403519221927) (lf 131403519221927)) (lf 130306960662733) (lf 1908921)) (node (node (lf 114910844559497) (lf 9372080982320913285148) (lf 114910844559497) (lf 114910844559497)) (node (lf 16443220149) (lf 114358336749576) (lf 16443220149) (lf 16443220149)) (lf 778333) (lf 3424565)) (node (node (lf 7896026205551489900678) (lf 105564659515436) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564843) (lf 127554489745446) (lf 1564843) (lf 1564843)) (lf 7047258181) (lf 3441021))) (node (node (node (lf 4764803079) (lf 6641530511643681980440) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 9371846809433940754486) (lf 15772016811) (lf 15772016811)) (node (lf 126458200121478) (lf 127556503011396) (lf 126458200121478) (lf 126458200121478)) (lf 68727329415253)) (node (node (lf 112711552835717) (lf 9297870667660967264284) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 2064508) (lf 1450033) (lf 1450033)) (lf 1513254010118275088) (lf 1148553160883421374)) (node (node (lf 12147990675) (lf 100066161770526) (lf 12147990675) (lf 12147990675)) (node (lf 135802505339063) (lf 107761535320076) (lf 135802505339063) (lf 135802505339063)) (lf 6510321693) (lf 3293509)) (node (node (lf 156136825651229) (lf 6715425586424339398702) (lf 156136825651229) (lf 156136825651229)) (node (lf 12953559197) (lf 1622086) (lf 12953559197) (lf 12953559197)) (lf 7047274567) (lf 9371630615761105649680))) (node (node (node (lf 40133852274697) (lf 94568200896536) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292621) (lf 9298059838636526469184) (lf 97318390292621) (lf 97318390292621)) (lf 114912455614601) (lf 16443416757)) (node (node (lf 87420906365063) (lf 9297969746852769595420) (lf 87420906365063) (lf 87420906365063)) (node (lf 105564995961004) (lf 82472499068936) (lf 105564995961004) (lf 105564995961004)) (lf 14430150867) (lf 3514795)) (node (node (lf 954862087250788484) (lf 1294366) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 35737953558581) (lf 114358739402766) (lf 35737953558581) (lf 35737953558581)) (lf 16980353181) (lf 3391835)) (node (node (lf 55528894341157) (lf 105564793733166) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 8560036937906308562980) (lf 4228243487) (lf 4228243487)) (lf 15638257865) (lf 94567664025616))) (node (node (node (lf 1138699) (lf 7527136356769936703512) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 138551351017536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 128656552321162) (lf 17114783927)) (node (node (lf 44531361898505) (lf 7822338307344378200092) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412517) (lf 7231871349203642138632) (lf 64324987412517) (lf 64324987412517)) (lf 65426781003799) (lf 3522845)) (node (node (lf 100615985504407) (lf 95669054717996) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288703129) (lf 134150485868566) (lf 106115288703129) (lf 106115288703129)) (lf 193520556818524) (lf 3244397)) (node (node (lf 126456052375686) (lf 9371900848231422787630) (lf 126456052375686) (lf 126456052375686)) (node (lf 1441187619047702576) (lf 96768163708966) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 13429720636300764741676) (lf 98965710602256)))) (node (node (node (node (lf 4630814725) (lf 123154966773776) (lf 4630814725) (lf 4630814725)) (node (lf 7046832137) (lf 116560312827956) (lf 7046832137) (lf 7046832137)) (node (lf 1026932878649892996) (lf 114361021104176) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1144045712696983726)) (node (node (lf 112709673787531) (lf 117657945423896) (lf 112709673787531) (lf 112709673787531)) (node (lf 96218744414351) (lf 138552156323916) (lf 96218744414351) (lf 96218744414351)) (lf 8707854109071898132676) (lf 1711436585662906428)) (node (node (lf 936845489248256140) (lf 9371720695450234617886) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 65424767508519) (lf 8707908112678497615880) (lf 65424767508519) (lf 65424767508519)) (lf 1558297154291384394) (lf 3391803)) (node (node (lf 153933305790472) (lf 116559775957036) (lf 153933305790472) (lf 153933305790472)) (node (lf 4362575925) (lf 1441840) (lf 4362575925) (lf 4362575925)) (lf 7852564517) (lf 3359103))) (node (node (node (lf 9597689991) (lf 85772107743256) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 123157516910646) (lf 59926672416811) (lf 59926672416811)) (node (lf 40136939708425) (lf 114362497499206) (lf 40136939708425) (lf 40136939708425)) (lf 68727329169461)) (node (node (lf 7527046280383705464964) (lf 7084324429206577840156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477615) (lf 123159530176596) (lf 4362477615) (lf 4362477615)) (lf 114912724066449) (lf 2089153)) (node (node (lf 12147990681) (lf 105563719991326) (lf 12147990681) (lf 12147990681)) (node (lf 135801968418983) (lf 82472901722126) (lf 135801968418983) (lf 135801968418983)) (lf 8389369933) (lf 3293515)) (node (node (lf 120958896808076) (lf 9297969756748374245422) (lf 120958896808076) (lf 120958896808076)) (node (lf 12684992669) (lf 127557308317776) (lf 12684992669) (lf 12684992669)) (lf 16040927463) (lf 85771570872336))) (node (node (node (lf 110510650499207) (lf 95667712540696) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915728511141) (lf 9298077853035035983936) (lf 103915728511141) (lf 103915728511141)) (lf 128106595131529) (lf 9298262528114529304756)) (node (node (lf 96217938911367) (lf 7822239228152575868956) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 101164197019656) (lf 1466419) (lf 1466419)) (lf 16309182611) (lf 3408145)) (node (node (lf 17044108140563) (lf 9298113863140357341214) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953558553) (lf 101165136543766) (lf 35737953558553) (lf 35737953558553)) (lf 6510338079) (lf 3440993)) (node (node (lf 125356406571173) (lf 109962840309806) (lf 125356406571173) (lf 125356406571173)) (node (lf 12953575599) (lf 8560081973902582349860) (lf 12953575599) (lf 12953575599)) (lf 7449960523) (lf 9371720687753653223440))) (node (node (node (lf 11476770955) (lf 9371810764144247308312) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060967) (lf 123158724870216) (lf 61026184060967) (lf 61026184060967)) (lf 59928820162629) (lf 140204310421719)) (node (node (lf 44533509398541) (lf 117658213859356) (lf 44533509398541) (lf 44533509398541)) (node (lf 11363716799950966136882) (lf 8707610875103090622472) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 135804116164807) (lf 3473695)) (node (node (lf 118209782161559) (lf 9371729710346070769708) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992472) (lf 107763145932836) (lf 864792845495992472) (lf 864792845495992472)) (lf 15101321425) (lf 3482023)) (node (node (lf 2617548809) (lf 9372080992216517935150) (lf 2617548809) (lf 2617548809)) (node (lf 12953526449) (lf 7674674288259443916838) (lf 12953526449) (lf 12953526449)) (lf 139104127590605) (lf 100065222246416)))) (node (node (node (node (lf 13221568645) (lf 116557896908816) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 139650057355316) (lf 3154485291) (lf 3154485291)) (node (lf 1468229558448218118) (lf 108863999754296) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 7986913395)) (node (node (lf 86321394720901) (lf 9372080980121890029592) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384938639) (lf 1736788) (lf 131403384938639) (lf 131403384938639)) (lf 8707854107422429315212) (lf 16980484317)) (node (node (lf 1237139) (lf 6715425577628246376478) (lf 1237139) (lf 1237139)) (node (lf 93694038668630720082395158) (lf 90169349013516) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1827027) (lf 3408193)) (node (node (lf 10268893321) (lf 139649520484396) (lf 10268893321) (lf 10268893321)) (node (lf 4094074925) (lf 107764488110136) (lf 4094074925) (lf 4094074925)) (lf 15638241445) (lf 3506559))) (node (node (node (lf 10134610055) (lf 9297861658262689251352) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 116560447045686) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 127557308317776) (lf 57729796874309) (lf 57729796874309)) (lf 16443662549)) (node (node (lf 1171471) (lf 9297933718055750565916) (lf 1171471) (lf 1171471)) (node (lf 3288702993) (lf 138552827412566) (lf 3288702993) (lf 3288702993)) (lf 114912656949392) (lf 1843393)) (node (node (lf 14295670937) (lf 109961766567966) (lf 14295670937) (lf 14295670937)) (node (lf 135801968320663) (lf 114358739402766) (lf 135801968320663) (lf 135801968320663)) (lf 15101305037) (lf 3244369)) (node (node (lf 104464276177038) (lf 100067235512366) (lf 104464276177038) (lf 104464276177038)) (node (lf 1564735) (lf 1933420) (lf 1564735) (lf 1564735)) (lf 16577847527) (lf 6346391609265000529936))) (node (node (node (lf 110511187370117) (lf 7084360455804573614104) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812916909) (lf 123158187999296) (lf 130304812916909) (lf 130304812916909)) (lf 1044945627757707400) (lf 69826975162455)) (node (node (lf 783713206245908618) (lf 105563585773596) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12148170899) (lf 127552476479496) (lf 12148170899) (lf 12148170899)) (lf 1531287651155091538) (lf 3391763)) (node (node (lf 47832447000599) (lf 9371909846634584522782) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 91269531746326) (lf 3825639449) (lf 3825639449)) (lf 15101321431) (lf 3539297)) (node (node (lf 1368103) (lf 116559910174766) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 8707691955289546227748) (lf 17114325175) (lf 17114325175)) (lf 16040943819) (lf 7527055287578597376016))) (node (node (node (lf 909820592747806859) (lf 7896125281440327368728) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 91276186993368266130636814) (lf 117661166649416) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 100344827939109294114947084) (lf 140204310192311)) (node (node (lf 79724190736521) (lf 116558702215196) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170917) (lf 8560081958509419560968) (lf 12148170917) (lf 12148170917)) (lf 122609976533143) (lf 3457321)) (node (node (lf 100615985488007) (lf 9371756731943835041836) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 127554355527716) (lf 516147) (lf 516147)) (lf 1892581) (lf 3252619)) (node (node (lf 7046832167) (lf 9371765743541136310324) (lf 7046832167) (lf 7046832167)) (node (lf 55531042086981) (lf 108862791794726) (lf 55531042086981) (lf 55531042086981)) (lf 1135037413930598604) (lf 9371765723749927010320))))))
set_option maxRecDepth 524288 in
private def p27752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34ca645c3d7191533a60228ce89b7716f46764c6587523192662c045198935be0228d6e996301246584c7f8a9631fa6dcc48d082d36de1c8838f068536d626785029b67059c0084db1819600426d7c6470d8109be181839284d309a41c5826e9b5b00f42174dab8b8210aa2f7c5a30bdd36a61698c7105a931ce1ed8c729b4f00ec6bc4da588d61272193c3270725368e2b28cf09b4300ec0344d9f80c6001c06e4cc5867e3312199c3331b3b171c0f546078a9a181a3a1c78d0e85366e63d83e88c431884292812709b1366613082d4996701246594d4d82461492273c4e71a99365e2d7841e9a73011419f8d389b2b0cc46554d9380f214926c8c043085d35e62e38d789a5b176469644fd8bb6149227bc4fd09ed1dc62ea87638c1e15f43b887870ec5363e01e842a99ef155467b477d8b661754397c6650e5e1df23b6c7870ed93636120859308fa0cba38ac7990e2a0e126c5c5890c3136262dd84510855361e33a83469b0b006c0314d838cea14226c0c5230a42140a6bfc391054535f61c582a28bdf00946be4307860e0bf41c9432f8baa17ba195c32b065e35a26bec495082d13de27b8524867b0cdc19e83929af711242e9472f8f0e1d8c2be46c78d8e1cba6bcc33303dd35de2ec86189aeb068466d4d738dce1bca6b8c22f072535be2de8ce89adb0f946b5c569038535a612e824f0725142e29084968a13142428f850a998f01246634349899e141a1a3c347071a0d226b3c0050311359602081ec9ac7010c2154d618a7a357e2af857a99570124655497d82e2159c283418f873a0e5c1cc897c8317063c006818a9abb35746af8b7f041a2e9a6afc21104322dd26aecadf15ae083c5684d5b804607526acc3c50aae340a6abc35f06a20d6c4334d55823e05226a9c53d0af5181e007809b18d1181630385810c09354629b808b1a1217b412487910e0f1ddc3834283843e0a0a6a7c5ab03b9353627185249a970e1c6a4c5630389351e197832b072535161ee83e103e1350e1ed83409a83047c0c44d3f823e053a69ec07501b934ee03a80b698ef31dc2924d398b8e07c267fc3d719fd34de29e853f083534d6190879d0e271e0c3894d338ac615ea698c07501691346268862a9a5f01d406d4d2d8d521852695c229002134a61eb83f88c2f0a4c35686169a4f0b741c94d258052052a691c5c30b151cee01d81ec8e631cc439d4d21801a003c06d4d1f844e0a8a3a2c7830e89347600f84188f170f0c1f546cb8f161b2c68dc7550add1e161cd83ec8e631e143984d199a32346c5c781f316fd346e10581ff16e134665b98b9903f22e0a68bc03900c934561d186948b1f163c21f84029a271864688c2270725188631085249a1f343c07b80e9167d343e58c80f1164d02f608f814a817302e400380bc8c3b0f7430e4d039a0615ba686c545080e1262685c3cb02b606e266fc3c319bd34261d385ed0d31341e1ce852d0aa634162b88d0387de34063ad875d0e4933fe11382c50551054e2a386470d41053627a86cd0de901b60a6800902a501ae036800500d533f6014841499f7177c2374cf980f2120c05b4501808e140267bc57119eb1a9c679c7970ea5322e1628c8a8dc31e0c37045018a0232d2678c3e30d5d33be2ce841299db167c2e94ceb8b9207b2674c33103dd339e172839299cb1134216c5bb0859338e16e834299c300a40a74cdf873a0fba66ec00f0311336e08f818c99b3133c292477b8b46124c20d46c78d8e1dea66bc5ab0056105a66ac5bb0855334e090839299a30a2c14283928e9701f406d46f18e961bc237dc5c10b920a92368c6fb0ae21b443af4ccf801e064265eccbd0de1333630482a8999716943014cc98bb21852663c5c9085533162e381ee9987047c0c34cc1896a15ea65fc5430dd932f63cc87529977050c0988010997304b409e8010996f089c1544cb58b8a10ba659c5c9085d32c62e481f0995f14fc25a84988edf1dfc3b74cad8a7e1262655c5c903dd1d1e3cc874699531b9c3aa47058f1a1c12653cc5f0ea91d2e3cc87888e931d743a546cd8d9a1d22652c54d19470ebc0db4ca1875a1caa628c54d18a1327e2a783bb036d32766488c9b8bb2180264cc70f0f061e3a64bc5bf0c29325611382a49927161c2c48614992315fc2c086148daf1b5c3c94c8f810217943954c8d8f2e1e22645c3ad07f132261b78c56990f0d2c642c3910559320e05681b68e57089c13546fd8dfa1e143954c8188d6149263fc3b90bfa1a82633c3c118cd31f663683ec98f71c7c373c78d0dcd1b6e63683ea8d9f1c9407d86cf0db531e606b81c498ef049c0e1470d8f1a1c3263ac4c909e931ce16e8c71844e0ec41c94c6f8a7606ba636cc5f0e3d31ae169826a98d306dc1d9814e98cf0b641904c658a761a5a30ec16f0385186e2d3841881c3186c2c2861c81bf037c00580e08ec31e841f587278da21c9a361c6c30ec215f2631c173034d1c2e3bb870a8e131e643844c61823e004262fc78d0f15317638e8c5b8f321bc262cc79f0df31d7437c47978f321e5a62bc3ab07f131561d8826698a71e5c3cc871c98a302c4376c3b7036d06c61e1839b05660fbc043872503621b5e36786ec87e703ec373878d0dad0fc61f9837907e1313e2978c4d873606ba625c557078a06e22bac469092d15ce2ba850f0ae531261ab83c107e1) (ReplayFast.packedGroup 6 0xa5406f4f0d8aba06ea785c00501c531e663c84029e1314ec1d486989e0f31741f64ceb809233aa782c71f07d13c0e38387229e0316643a74ef18b46007c22a8ef09dff16642e94efd8c7a18aa77dc2b30fa53be635886149a5b16fc6964ef78052355277ac5d91a453bce0e882649de3122c20b4eef8aae3b1a776c3c507d93bae2e480491be53ba62d185a109d53b9e2b386750306141a772c5df0a493b8e2a4807d0a493b860108c9e8ca705ec0c080108c87190c329858a81fb0afc02680fc9dbf0f742b3818303853b76231845d0b7610ba761c52f1d853b6e1ee816f037d3b662b3817103813b5e2b3817103853b561ee817f037d3b4e2978ec31da332a42b74ecf8a5e3b0c766cca90ae11b762b980fb0dba1d7a765c42108b53b2629185210a0d3b1e0dd8ec5997a15ba761c3a5010e06ca760c081017e045a75fc5db08dd326626484de97d30e641598ebe85f32ba45f4820517a10aae64c82f8854f0aac1c782a69a1314ac7368d089d7f087c1244eb18cfe3ac275ecdb705493aee0ba81a69d73029c64f4eb798a61a9275ac21f056a1d42759c04103d13a8e751878e9d6305dc1a24eaf87a615743534ead87ae0b241fc4eab8b4a0762754c3d71d5514c61d285310c6e1bbc3ca8ea8999b048c312c62509b10dee05f8ccc863f0dec18f41d78b4a075a2d4c5a90b4a1a82652c0a719493aae1648c889d5317b429b869a9d4f14dc6844ea58c6e0bda751c74509bd3a860f28d429d3f000c39a4e9d878e1a926eac3d51ba91d261d186370d2d13d63a484f49d370edc0528129026a392c28e8055002234ac73c810300fd3a6625c853f0af53a560508e949d2f089c16383e305513a5604a80109d271274748c4991d1f168c20c4e8d87d63a2e63686989d1332fc01080991d0f04a400842f787460bdc34b4e858e261bd273fc3b71cfd3a0e2b0857a9d0307dc5f84e7f8a86392a73ec37507f139e60528e7904d539ee73b82649cf3099409a8e778b4a076a73ac4cf0a0939ce0528c9e9ce3320c24e4e6f80820042721c5831c8539b63c98e6b8e3615b2734c309004e076a733c0a904d539961ea836b07f1398e2b1861c9ca70f847294e6187a61a9462c81ba9cbf171421342f799320bda72ec5ed1215396e2f6899a9cb30b241eb82a89caf198c352424b85de092a298c39f0a62395604681b29ca7034c6a44e5181a60aa2727cc910e9d07ae2de81ea8e931d243cf4e4d8b8a363a39cc46f0a4911fe3c8873908fd392e05281b69c93099411585fe9c8f13ac722c0290efd390e2c485fe98af0f541b18c5683ab009c0ea4e4187a606f43528e3f82aa19641a24e3d922602344564e3b8b3e075a71cc543194538de2a181b69c6b011c2144e33833e3502718c59f1c5f00740ec479988a21e62630c03f18c138b609082e89bbb377414f818301c538ae0218daa8ebb01043ae4e298e2a1c0c1244d8b8b0e362a713c3f5072535ee2ce8d7a9c3316ac70c4e258ace0712311c62305d137ce2d5802b1be5388e0f68c7303dd388601385a90622076a70fc025082913fe27f842e9c3b16ac015841a9c3701e467d45e18bc208ca70cc02b0831111e2238db89c2f16742298db9804a36e270ac30903b5384e0238cd49c2311a42f14e0f8b76174a706c2dd068937d60228df49c1716a40ed4e0985ba0f6c1a24e078a32141a702c3b10e55380e054849a9c0300e40d180689bff007401d8df49bfb167c0ec4dfb8a3e15ea6fcc03900c537de0cf80629beb16f42cf8df383de07b40ed8c7303b137c62d581da9bdf0eb41fc8ded871e09aa6f5c01f08aa019a6f4c5ab03b1379e12c81d89bcb00e40d180629bc700740ea4de18076018a6efc03d08a2019a6c4c03d1b11128601b80628937126c28e84a09bbb0a7c6edc5c303e1376608f8db11a811d7614f875c97cf2f9c5ae4dd787ba0d126eac36907f101de12a85dd00ed374e2b787010ea937462e381ec89a30b942684dcf845e162a6e6c4e90835372e2c285fe80ef01dc1194dc9807a018a39bc3df07251cb63738c4e8b1f0e2c0db44af8b1e11e43968737095d371e2e0842e9b8b0f942b481c49b8714fc24b458f802a163a6e0c01f1aa3167420b4bdd96ea2f745bf4c8787b206fa5f3c4f117cd2f7610a8b728ecf1d9c5ee8bcb03fe2f4a641c5210af531e639b872c98cf158c0e04bcf807a10a23ccc03d08591e362b481c68f0f11ac03f478387b6321a3c0c7310961163e23c858e8eff168c20b47778b6e174c35a8c908ee7024c008476b87ba35223b4c543076606da3b3c76717ae07ec5e74767840608545e44765851e1d762e181ec8eb714bc0d74751874e35423a7c5b70ba51d362a68c828e830d3c633472987c231e2377c7290ddd1b7639486dc8e371d743ad46e38eba1b8a364c71b0d911b7e3a886de80071d4400147338ea21cca39cc7770e711bfe3bb86fe8db31ddc36c470f8f061c3a380c78d0e011b163c686c4823b1e3408e45178f32145a388c7990e2113363b984cc8e7f1dcc3c044678efe119a112c77f04491cde3bf873e8da71e1c369457d8ed615f239ac7690af91c663b3857c8e2f1d942be45178e9a145a380c74f0a2d13363a084cc88cf1cd423346df8e6e119a1c2c71907091b1638b8384844b1c04112411d8dbe0472001c6c500051b2636480029b7f17042134dbd8a86)) (q (ReplayFast.packedGroup 6 0x19047ac5067899e41962a2840709d5418e2c28600a0c31e5c83086091d5d41861e58c5b0f2e3c3418d80bf0e2a0874154505f82fe05e4008505da0b60114151431b879a15747a4831b0371416e15482a320b3170c0f74cd98a8a336282bc00501b91786003806280f701ec2f05055a02e006400580b2a0a7135429250518632065a827c39907dd413637a904b8dc206627ccc145076604dc3a686071f313ff61ee8ffca093314c72b4e3f8aba0f4c62d87971c7d411e3028b9a9ecb0b747b250218ab64082822c3130b4a3e82119c2330725410e1e383eea083159c0e3503f98da0fba81ec3d9038940ee2b38183038d40e61078bf08d371bbc34d4d659aca0d1281bd01d1ba20d12808d01115ae2e141028ba6a02705540cc4fff8b6e404a740cc7b07d905362ad814c97af14d40d74bc9a02e00647ff4ae395c62f5c7408afe95c72b8c1028211179140d62a78c9f04c21a82626c535189940ce0fc8b84a06300dc01d82a2a05f13045ca502d82e63a82571cae303f22baa0f4c00b03d140ae04481aca053148404c807ea04f0ea424950258426085c0fe8bf895df07ec5774c6f875231ba811c4d30cd219047d150218992053280fc6871ee131661e98c58a03b0b741a04f7580723dd234dc7950d35406e0e1803f038940663c48b9d8f2e395a13ec27d1739405e00c8062a02b00e40c350138b721aba6b2c5c71ac934f601b8d3c9fbf1be43cf8f4896e3156c1e98e5702ca3f7a569cad3041a08045b84ad395a607d45685011a022080c1008adea0232e3c10c8ad2a01f0bfc1c94d9f806e367a806c20f16e1402e16e866f0685402601c818c86471c4c19150078032099262cc2270546325405f860918b23c32802c03b1ba1400e15482a30b86400601d81ee9fff002c05a4ddb8076376a62ccc591d5d184e1f1861282b30f84638411d82b204727fec67503060d127fdc55d1a153fe629b847b0d313fde00281e89b3b367465881e9008a14227fac3c106ae0fb27f9c39d0d2d3fc633f86ae9ebf16fc34046138c2618447af4fef9f72124a7f6c5c71ee13fae04483f29fd30e3c1364fe78736124a7f2cf670f413f8e65585089fc305d421185089fbf31640dc4e3f9e9238fc0dc4fdd8a36148c24f4fdb8dce0b047ecc71f07dd3f461e38fd086f73abc1bd8f0c9faf1b5c7954fd584560e4a7e9c3b103a619341894f818aba3e027e8c7890f2a3f3e7a08f669b6705b46d94fcd806e019a7e5cfb918dd3f2616b87149f8f0f3c0dd4fc598be1a627e1c2df18e1319629d83a918ca06ba7e0c64d0d213eae06b8faa98cb1b5c6324fbf838a01d47be4fbd8ad218727ddc12f028200427dccc7b07dd3ede62e83ee9f6b31740dd4fb38ca6070a7d8c04503d93ebe06d82ac9f5b0e441c583129f5703540084fa9825600427d3c4610916117a63bc1c318ee06327d2c5330d353e8e170862a9f430c4c7cfc02703b13e760cc86e38dc61c926d1c66d1b453e6e16f80108b5b17ec0e985d10c9a16b27afcc7105c2162a33ec545080e3d7c27546798cfa19e27ccc12f002108ce234846b04653e5e11682ac96772edc5bd81f917152ce659d8b3903f22d0a7cac02508c53e2e7c581b69f27373c1c94f91804637f27c7c04308bd3e3602081ee9f17008405b4f89836e008469d4f8798f60fc23a8c2c10ea1343e6878b21172a03ac59e4f8581ea2c8265bc3e3196d3e0e17083929f03030c0dd4f7f9e0e342a7bec1c3038a00fc06e4f7b98ba0fa27bcc02508353dde007818c9eeb00dc2424dad88c636b422d4f73807607a217dc2fb07253dc62b483e50d5d3dbe309858a9edb0aec66f46798cf2162a7a5c5491e953dae1158e109ed30f0463e4f678e4e0fb23a8c39d1d4e1d443ca83810e4e0fba7b2c3dd07253d8e11585e29bcf008c6f34f6182ca156c0dc4f5f8a46125a7aec22718a916b620485ac9eb70d841f84f598b163c440f383429eaf09a4136822705a53c4633586730b15375e16e8dd684931c1c12440fd811603f274dc1371d3537760228ddc8c0f001c3034c758aa631d26a2c0491a893bee15d8efa805f00bc7884eb187be3ac2730c55d1cc13d561d081ae9cab0e9472a4f498aba3d2272bc3cd1cad3cae1d48f2a8e9314cc3a44d7b8b7635ea27fc5c109fd38ce01c8e329c970edc7254f5387b235226e6c5a71b9937a60158de89b83115c6e04d4f8056353a7a7c3d318b61e5c7a74f5187b23b5a7a7c55d1e9206e432c81550a0d395629c8e549e9b14e41f68c7b1ca917be66b85ef04c93d2e0db807519753d261e986a49e8f0ea429d8f458dce06ba7a1c533075206ba72bc5591cad3d062ae8c5b0f2e06e418c86a4892714e42494f3f8aaa15ba79ec3dd05ba05bc1b28f3b8cde0d1279cc5530a5e15ba0a6c14d03713cde1aa83f09e6b156c0ae81b89e6715bc798ccf30d493cbe68085709e5b05bc1ee83409cdf0a9415480751cdd3cae29d81b28f1b15340db4493811206ca242c3e50f190c9624284930a490c8e192837f064535162e4842f0ace35140e14dcd80523732794c039023e067c0c64df38076171c6f94f278bb2170430a4f25800a10aa791c56b0d813c8620384629e3f00fc0714f1d86ce0dcc0c54f1980463c6278dc02b1e253c662d2826303b13c5e00e8f129e2b11442814e0f8b32383a789c25b1d553c4621b841e9e1f) (ReplayFast.packedGroup 6 0xe6c5814bcd979a409267ac55519ea15ba87fd1330175103620690fea26f0f1c1e183c1138d2d46585843f16252d1613e8b4516a209dc5a4427d980a09f45f75135874e1a5a899c00f029544c61d281b2a25f3a9c45b51198d021a424c8c3a513213f164958e571279302e1ce8fc497db002c00280ba96073a040d94aef95de2fcc0fe8b0295df084c5774afb95f62fb41008c0aa20315542ab855312bd169e2d3841aa1e3030c87850e18aae346a36bc6d71d4d3f1e1e28f34997b01146a04785878a1e1258cc0c31f8d2b2665e857081eb155c37286e718b61d540dd80f10ae103ce87080f5159203cc58c4f79892a3de283cccc50a051f7683c91010fb92b2e10881f7180108c611885e28fbb1f7407c8aca8fbb1f745a75117a22e2c2c88c8b129807300c58981ff15e544b61d281aea2570ed43504e6b9cd61e7a798cf310ae144a61c683870625449e2aa83c71a0902de0078009016d44962a786a0a2470f1c67b5121804234c2694c3ab1a5126461d48990840b2b545cc82051705447e2218c2ca23b386412c849a95ff2c1c57f511b873606ca88bd117185e10dc61c5119886a2c3288bc43d088630aa88ac52b0a52294a889cc0d15fa08345ea5111873a410a887c52b0a52203a886cba3176e086456d459b8b36167c1894c0383fa085c601510b8b3a1062534c52d0a5229a2884cc5d209d441e4738a590112202a477c52f0a5614a44774f4d874a3d32321c3b50c861a82799c5551e652fc67c28bf0a04b2f545f781f715f92c1e8128b0703fe08545764b07a04a2bd40fd8b06892f152c24b4bcd979a2bcc0f98ae6979b08240fe8bcca20b153424b4d399a72140a051c0a30021440e1e283eea2031f7483c5033a0662dd287fc13300210366003800501b12406296852f0a52240287ecbbd171a080c5d250fb986e30fc21e8b0e9f53168c2094f798b463de2563c01b1f5201a207ac0ed01d22b1a077c39b07320e7445f40e781ea03bc59380e715b503be07580ef158d43e601e801d00cd32f665e81b881eb2cfc58c80f5159141e659e907917293b162ab8ec503710c1600e8fcc85f70c1417d473785ba1cda5f2cbe521f207e41088af2a1f32b9c1028bcc97cb2f9458981f718053e167c28b2701e62b6a7c2c0f701f22b1a5f8cb951f0a2b5257fcaff17d62fc410c8aea95ff43e457f820315f143e61028201181d43ae1a681a6a03b00fc020901c8f9b43ac3e6496d807a04623eec0ed01e22c3a3e6c7cd12da0afc3ee4c0584f209d460250eb858643aa81fc39d207e3fca3c6c0a70f1943de2ab83c521eb15c465e81baa1e73c1c0dd50f1879e3bba877c3c319be413c48a4a918a5a14ac2948a909d8f155c1e28ec6a1db1c6c2b950eb856e0af43e54f7780163dda3e6c2b905621f321bdc79718b6089c16383db06f543a62a48e4aa1cf00340028150a1cb395463d904e85030ac414050e384d6009c73b4281843e0a020ebcde903ae356c24d508385b20e847fd908305e53236646869899a305cc0f28346866f0cdc6684d4f8a9206da0f8c04503e117866a781dd0b4a125a06dc0370bc2036a870cb2115aa039c59e5057800e415a86fc007000a036a86ed0812011436e00e80628c4f189c174432185b20f2c19047618ec2395a86cc39d069e1d243c5cc6d0f1534d60b28d34a1af05d486ac037034d3ece2b38fb2a11b0eb41eb82c521192a763a48a9c962307e458850d38e1a0bca7c0c3d11f0143462b38348a19f0f6c84750cd9646356c5ba4f2d9e5a0a3476d50cb804e0992864c39d0d31431e10f839f0d894316770814ea1870d747c38f54a1830d3c7bd50bf87720e4a85cc545093e42e424e450f8a1e06ba85ec00f001a037285dc66d06911abe33786aea173101c261470f87421c3c7aa50b78c52135417450b5877217f483f8c7ea0d30f4c83450b385ca0d0a17ac2d905e919361e3864c89af135c31550b196462e8c07b8b92a15f316c3cb837aa15b18dc29982f69fdf0e6c7f750ab8c8e31fa854d0870dae1d22853c35d1d023d52852cf470f3539f61ec8e7c816b006405a50a382be34d2850c2e306891d063318740a13f05740cc509b98b61e5c7868eaf017e426a367c6cf07e10c9619284eaa13b1304593509b8c120ab27f8c3df1fe140ee1ee903a8537412c374407b853601ea69ac3cd0cc634d472b4d659db605bc6b28f2ca13309942d29090a12f0b8c1c950958046424e2cf81da9b6f0a146db5091803a076a847cc5b0f2e38fc1c8837aa11b089c647879b0de60dea845c67502ee42266c38ceb0a11192e2cf82688c7f192c31f8f6ea10f0e845eb508587820fb2647c3a90a761b9c62f8c8e86f70f4c1bd4f6187963d82647cf2b191e1a62742c02b1be11c3e374870f05e50c860b2855b06423a140dc50838e1e1bd2840c009001a018a34dc53b07521a6c795507f84d6099c0118e0aa06740cc5d3507d8a42126283dc6490a9641d283cc0ef15a9091e1cc82469edf18447b75077800a052a83ac3b5208a1a82839c027062541c615482a5008234ba837c00b000a02da836c55d07a606e232ac3b50caa151c3504f4187a63d02786c3d31e1941ae1f08d8501ae00e40df506987da31747fd4ea18b7e3e5c0084695845a026c3c3423984721a520bfc17f1d4116862d086009fcb0114153464d9fca1a9a320c2dd0c9a))) (q (q (ReplayFast.packedGroup 6 0x292c8e389c2a44312ac2b9521f8a5612a48b051fb87c2034c0df51e587c21d3a8aec5631b66033c0e044e187f61382630c0cb18c13d4e1d78f531c6d44c60e2901b1e9541362a9920e8cf713540bd85068cef19ec33b858a9fb714bc79f4f53a2ba486c7a94e8b873a3a2c1f740878736021c7ed91308d97155429486cb0e91176664c85d91e69310611391e5058e0a8c3958c4104c940861cd91b522953bde77b84ea8dc7067437183ec9e030b048884ef9878e0e5c29d90a68e9f158c6a48c6103851aae1e28629a09a06e230bc3c71e65184e0ae90208bb31d1437a42e79ade365422d425f86623dca128c5b70bb23be42db85d90c2a16dc2cc85d90bfe1d3c8fd826104be094430b86891e021adc355839305a6162c14a861305ce18a4910851d0a8a01fc90f522189d61494235921fa43a3144036521d80be01640084d978cea05dc28444ad887212b43988d96a43701d40108c60a433071490bc387036d48561d58eaca427158c1dd8e371dc235240e1807518c148460218428a2ef17648bb520f8a5215ba906c4c90aa613ca6dac55f1b69482e2af84cf22dd48260b48173014545b62ed807908dd1e0621c878122d9481e0828fcca40b0d9c67151d78a5a15548eb513b8a6644ea901c01f082948061a790849c9b393428251ff943a25ec2f68a0ca0d30d5c83451fd803600e408f818d1ac2053a8fdc5990c0147e62de900098f731ec88851f783ce18528e1c6870a0d460621f8a7881eb0f141cd852f03661b9c07a8fd89f030d748e14e05899e13aa6f8cf6d18ba3e026b3c02b1bd238146f840a3812e028a3b9c09f0ee531062d28ef4966700246b34b31a30229d2252c4a514f12cbe5998c41166211dc5974c4188f611f46164b3398822ccc23c8c30840b300c10251f586b60af41f851f386ca38228f8c2c307e147be2778516a3db0b04827508f87b6423a728c2271ca147ae0698edaa3d3022484e51c58a5a4712680c52f1e7e34048a551e78e5a1d528f2c227058e0aa28f0c39723c146ae62d8797189646ac74e51e3855e0aa28f0c35d07d9477e1b38e3e9ca30f8472851dd873a35628edcec71ab209e467a51a98ace463a8a5c39b23152c061ea8b00a0730d8c6714c0f87ae0b1464a4bdf814a0992584c55523512c061b18e0c95d32c045ec8bdf04262ba2580cb01161208246084b01a296081c5804bf987a63cd23b3c767181e081c10581f317f1303e60781f520711b7605f86dca3b30ebc6ea51d78d961a625e9c0a909312f2e29984c922752bd610481f304162bd2572cbcb17a607f45724c0f97d607e460751d581a640ea1b4c3691915474e7bd8fc6a3a346bc812518f81a6463a646cc8d1d5d473e62884c0a39b0f0c1f751cb874a09040d94d1f858a347a8e4c3af07f1471e0698dc4a38b0e7468151c39f8e317477651c18a5e0e6c8b051bf82ba3b128decd0107d946ee1ee816f1c193d9e0e582bd17a50bde17b879506fe3d9a847c2d5211d46e62608bb8a36f0f9476b4f3b85ba0f7c79d46db87461b6c3a44b6f89e22dba8dacc7b035d46ce1ce8ff4a3630b741b183d5068146be6548572a35b0f4467a4bc397862e941788b7ca357055432c8508a0170f7c80551a9895215c28d3c659234b155474e51a38d0a3dc28d0c4f116c532861628ca0a33f157c281432d865a30528cec55f0a0938961ec8e24a3370dbc6944d1f87ae347a8ccc3e11dad465e0fd8ba4a32b304c21b8c14a3271594292519197562ebc21b8adc9593155c1e58ac8a31f0f840e246d78dae39528c6c3e10385462e1e383ec9faf0ea43738c5f1ff23caa7cac62d18c92bee0408fd71e112bbe5778afa983700647ca432d983613c45b04327865a0c9a8c4c5d90bba0aa2301c57f0b0a180a8c3c1a3201103b65cb8add01da2d028c2cbbd176a10e45d75183977a2e5c10a8ba4a3031294543517fa2fa2e641078b92a2fb082c1038ba68e9f115c2ce874e98fb0ea463e8f08a2f7112c5e7517988f62a1a70ac5ab005638528bbc5c10b1537de01c8df6a2eb03fc80b517388ee2a1a8b8c57f1cd11de6087806a8d873a1409f8e188c77187c31d86c30ef145be338850298f3386425a8e1c8b2711dc2c98c79096545b60198d9699f733ec292516b904e17b4408516985fe38b28b3c7d3057a201a8b2cf3f1a0242128b1c29b17ad45861e285571a09457e38f86e70eb545762b183d9038531c61d88c711faa18628adc0a709354566234849ca2af09646f4515584b23e42569cad316ea2e140fb8ad69f970e747e551539f72313a75bc3c70ab23adc8884e6b8aaa39ac74e51518a461474275514f934217b4547514d8abe39d2406d14d101a1294408514d895612a453a4bfb9102214c046883c97a32f445748b0903ea2bda5e8cbfb041a08045e84bfb97be07dc5fd514b842608345ec4f318aaa3cc28a4c54509d541de00690769f670f647d9514782b60f2c76244fd9dd213f42ff4d7398de35cc0dc51459eaa35cc79a50a385b2428a8a1c1c302ce3eaa895c649225545062dd8426a27f14bc3db513d8be23842328c5f70ca21a8289dc7490c6e3a8a0dec3d3037944e61e88f32a2671c9c1f85035877240d2805c367201540ae29c902a93230e6c4c8502587421d6a26bc2e709ad13fe02384fe9c8315747204e79876e39e26ecc03f1bb126ee1e689ba9607) (ReplayFast.packedGroup 6 0x1dbc38b4f2b8452417a63dcc7b189936b61db92ea8e7f0d5c52246658a7e12d474143f387e63caa265c45b0b8a36b208ec3b325d5000e30f86330e321cd439f80030cca132c08e52f59f561a52939c2c124e54a3e7a38754a4cf3f0c639818c9eff0d5c7bf40f5a51e1a5a075c39d24cd03a607a80eb01d203dc87b52f381623282978c75324e93cb616e8f2ca5df0b746b252ed8cb240e65808cbd2071450e1f09143244d4bae71b802107030f741c080751a914ba690d8c9ea5cf36bc63f4125824a4b96022818ca5c70f4c62d879706361c528e5c53b0dca1e248e58f088ee315741e9839707de1c743cb86a70d4a16cc5ec92610c6218d43b852e1858a0dc469452c388163b7233bc67725853fe637287530f123cac7fc8570a5bf312c0aa8242a5bb19d458052db8c9e419a77ec2e51df94b6633886690b154b5e116905ea5ab36c40e252d3873605942ad8f06a5a317e435052cf899e15a428352bf82e2090a944c3c325114a1e1ec8567257e3892326c5590c993d2e0da81431b26486c7a58043250d4b362b38653038d302e60591e0a597026c0568010a593101c25b915109314b1e0c08cba85ef0e7429682f724754ab6053854d026a04a49564f69869e3da2962c567099e04c40a18d931dc6194c0088423250d364e2b384cf0a92070490c8d930ca54af62b38db103824af490c52c38ca64342960c5671c4a0f6464f92bfa436070a95ec0930ca51e2e75382b30f150c962678647064a054a95dc16902e61dca90bcdb1242d4ab60db83871b6206fc90c816d255a36ca6d8c0cf1b614ae676d92b31b614ade1f08fab037d423e1b6908ea56b4acc1ee8549037e07140bc85210b1e32ea959c0cf1da94ac69558dc4a55f14b42b752ad8a42163a955c0cf25414aa60148dcd0836168c8924f29a0be3ca2953c3671c194a966b68c9f24363712951c4b91a654a860658cbaa53f157c1a44e91826a3a4294ec427085215fc0028416a537011c2155299997e026405591e4a52f12fc6de529592fa14143388d6280cb007c01e8064a5270e6c1ae8d9b1ea94a46030817112fa1a1c0d34ffd86ae3a02758d21b197d319616e8ffc95f70b741b28eb08cfb101c632862d0cfa45442f28afb1a194a3e31686990bca19f284bc2c7212d4a361ce8eeca517150c2bd528985763fba660c53f19814a1e2b38e74a50b01341af819ca5070eac693528193ca030c4a7527f9f56071a782c3c7043e0e64782524598b61e5c922527da4ea44ee65492428f270f240f082b904fd144e3a4913b0f26144c38d920e9ed30e747b48ff2a4f7010c216458f8ee6163c03f527982521dca1c0c56320be070a11dc48b1f5108de1c0823b046e3ee67dc81b2a4ef46bc7a152758a562c22939c399224d380692a8e00a4e331fc360526f845a01fa6a7c0110292053c04c8d4ea4db009c8494ea585b23a92642c38d19093a4629f857b0a4204e40538e9104812b860fd820715c130261cb9126962f19b47b84af78a86357a17cc2f915ee30240fb8b1695ef08440fc8af6a4d70ecc3c64c5d9a163174624526986aa0faa860c39721813d361ad8f4ca4cf155c7db52658a5a39b67368748a4c70ec439b52618a5a3a2a92fc19515b949763478204a0f332ac83c4f9b8a961a8219dc1d11f350cd619d83350725496e0fe8b8aa4b3007c01e844b00cd495e33582e5068944961dd9124a42f07040df8519242d4956004800503192c865909024a12f0f6c11382a303ca0ee492a90971d2949561dc83db044e31066738c40a4a70e6c6815251873646d2320c3670c8139e609b8e789f030e5c7c04b31894a2cc28b6c5350359428e1a990a2a14f0db48534df7803637da33dc5670cf540e61ea90389c0b14f47024f3b86ce3cea328c54b0ca106f62ae81bc891312248b6524f8b3e42427b5c5f51ed531de80d8c769d43171c7504f5987b63d62320c3db0c81447612d911ca1070d4c841524d85ca18aa925c3bb18fe17f40588e211ead4926867871c9ad70f148f64c619ad631846e251bda37a15ba6a1c2e302d2350a733c3b90bfa399a605cc0b0e3d491e1f1839297bf0edc5ef52459e1a09e475751c1897634ca576c2d91a692b9629c8b0283e72b940f9820915d943061e290c11ec13ed63248c7e81d70e6c1e2855723820fbc0758fb4a2a70e6c8a952438742124a7f5cfeb1fcd422e1b6908a835f0e6c29c81aea4832f94596c68f15a52c8637387551e712c7e7a3871e848312e4738423d847a2cb41208b1f047e2c82856cc6d06fe42b291fc2d9215948f62ab8d0aa47714b47f94e8187363a046264c118aae14bc1f68b030e3a1c940408c5b0e3606ec2b880bf094604525ecc52d207d0bc65ec82f1182148e62ab8b18a46f0dc41fc4beb8976354a57ccae515f207dc5f54e718a7e39c2636c74918da478285dc55b02ba1aaa5f3cbaf178a13c45ad4be397ce2f8a853c1771b0d3c163628f0497030e8485342438aca42ea11ec241170208f45cd4241848609045b94321869e0c8291acfab1b8948ce2dd8d90a46312ac40c516ba2d61f4a917c4c10986114c24f522d85523bd41514f079e0e06e28aec00b000a4572915c53901122c0a914c3c3056643927dbc3c505763edc58c522787c23522912c3c507361e6c3cf87a10dce1be439381b31e1a03a41f7513d845e44f2911c3c70786)) (q (ReplayFast.packedGroup 6 0x17d62fd85f50b1527764ee8010904314b42948820992b0f1c8f04bf3a1263a1422f4b1989522a1a4ddc3c707a226ea4e5c099139529ee2558a7a9613173c2e8858a952319a4341889e94af0f8493f44d389a6141a52ac35706ba27fa42cc859142928961748fd48bf343442fc8152940314b42948aa093bb34ac3c345f98bf217cc96c49cb8156194a4e4c51d00fd26e66638e2b192918ae89285f90be64b64315858a913f4c3c892462b89a618aa447c35503c22fca432c2c31e6d18be0bb91f28bdf0e5c90045e782ea4caa0e6c09903990cbe17190be84ab18bc628832f04aa29942f38145113a17bc2958a8a8bdf0f142ab8a8b142a12a479791e08bcf18bc197825514ca31442b585e7204617bc2a78c9f0c9244ac04c89ca8bdf18bc197825514ca179c2ab8c511522223c432875318b648e468589e918e628f22f3c55718a2179c8628121113a17bc907933510c917be1e28557076e1d4c3af8c5b0e4e48e468591e113fe26e41ed8d108bcf0f142ab85ef0bcd2196907857109522a4a2f7caa3142a31b455945e79522227c4428865112a12a47364255865e18bc2ab8c51076e0f4c2f389c9099e15240a2813102861bb46a78f2302a6191c12a826109d617bc21191ab0ea649d44ee887a93db14b42958a8893bb1c743a991e124ea282a4e4c5e7065e18bc628856b1e46153c64f80991392408c324912b13973eec81a85f90be6162c33884250a124ba401c876e939343140908c5107a6155c44589c913961d4c3af8c5b0e4e3fec8f089fb13660f6c98b49cba4ea483c54249c99f6e0e5c50849b18a36135437680ab029d1df62958a508bcf31442b584c126722ed2197c62f18a215ac09c8135065e179c64f92a902520264008932f264e13145da45e7827231445488ab3026e31442f3877189522a2a2f3c1390aae15c43aa8c5f142a1d24551432f826a04e43178c510bce0cbc64f932d255204a404c8011264e1dc4294852b151d1dc62ab856b0ae243dc3a980bf235600f43b7c4c10fb90cbe6288137046a27245448139152226c4276877d14160cbc0788770865f3c3473086f30df2317c3cf923b21923abc30f86350baa0cbc2d9876e8efb155c89185710ea61d543af8c5f0e4e1df24e4cc5102722a441e981350aae13b42548b09224643dc3a987550ebe02fc62d91ab18be1c9c62581550efa284c1cb83ed069a04a40d3803d1a564c84008477d8f2e3d2491d90c9251a187c2c88f410ef926c62ab80c31be23edc87b83970952283a2f3c135027218bc62891150bce327c99692a9025202644d88011264e05d41e985570ae233dc3a9860918b61e5c7868f49017e19642848049054e272a4d8c5571632295462d92f08bcf04dc09a813918a208d44ee92391e1a02fc4d882272642298c2f3867506da334474345e793ba3c340609239152229441e984a9161233dc3a987550f2e317c7a485b314060e8c3a486970d32289431a86310bce4bea4d8ca9113a226c44e68ca7139127763798c5b18be1d4c93a89bd94ae294c3a48a0090bb12a443d46dd8a56250a317d31d129e159c6288a610c5e3c8c64f8ee10102026499d89f51532194c15d84a90dba070242cca3d15460d4c559462f8c5e3b84791462f94c23d2c2b3933b0c5e153c64f80990ca6070c0e080e101ba4c6402180412046192489585f90be6098c2c591290ce21a3c2e5472f873a449a317cc511e964cec76f862f0e5e1c9438d927515091cbe397934113da46cc4e0472fa67e2162317cc512676155476f862f10f6483c3af8727268227748d989bc8c5f31447a58a910952448c58487530f2e46942d9875f0e4e1d5462f933b1dbe13b442e93410c5e27141ab91f08c5f0e7434b8699236618cc31785e70e5d4d0615d8f6d189228ea42ec75f0e4e4cfc42e82c322214cfe7b6888ca67b0e3c80d8d2aa677159c1f081c5038605ec7d553398952294299bc74914b52516294852b12894cd62958a92a63b314409b931d1272251c4b484a90a562494999c3c70aaa0e5c1618d04a66312a44a14ca78e92329c584532f80223f843438ebaa65b04d464f8099025200440ba90350d161a0c0d3803d0a114cae0b58010a653026413253278946203490e932588461172991cd2b07253aee008921d1d753d2e2a48f4b0dd94c8604c807f0a3a1bb21a9c353247d4c7e04c8fbaa63b4c6c09a8ed9236e15ac34390d70252004403a8c9f0d814c6e09a8ed902e2142433d897d0086146c00880750dd94c660068005029d4c5e11390bea62b12d4203845c844b089438a531383ca1e0a909c3e124253ee609282a286370e6c7dc41cf8732340a0b0c397078e0fbc38e87971e92316c836871f0e1a05820e6c0ab002105861cf87971d5e16cc62d865d1e820c6c0b082f3039a073c74f531186ce3822987c5f90be6162a368c5570da248e2986cc9305d1489629d92251e914c2e2c89300a0530f84113813502524adc7d58db320520712191c3230f394c2629f85770a492a36299853715194c1e09492b6929b0f144a653058816126a981c4a309394c063b7832ea5ff0dd4645519b858a466a378c6f10e914bf62ab894ca5f74b8c112871684af093412b83928ec718647b845e98aba0f1429b839d1d1640fc1f785e90bce1c743cb8e9d1d5e16cc30f8762a5f30f1c1e08a46a5ef0f1c1e2895e8edf) (ReplayFast.packedGroup 6 0x39c2b5876e849b42548118b08830b389407440e7808203a41d683f707ea039c8458d9d030a016402f824d0e6e05ac59c81211c4d09362b584c116322e8c5c581f504062dec5db824d201e493a0c2c0e72116367407483f507ee0eb48088ad3049a403c93640e781ce061400d8de0830b03a41fb845301ce37dc6c340e788a619d407483f507ee010435b856b01c2039c67591ab1b06357422f846102fa061401587370981039e859901115a62c2412c8f6b0982039a282cba515ba08045c6445381d2389402086b70ad63674229908101c2405459c825b049a096486d803d0a121a142f1845b09823f7428285190a42127a2f1c5090b564b647b585e31c3a148473a4b3981d238940208dcb0a121a1459c4dcb88a22ce69408b3888a7367407483f7008215ac8088ad30d0a096c12c80e70982114c2268fdd1b02140c28c922e9a3f128c68849b9929e222c5088ab111f2420c51c480d8afe372a020c9b91cda03a440689b9075a0b141eb8d231a3e0dd47a892e1044e1adc690900700823a1c1c95007858a303c7278afe9fc71a442c185870ba5348e113903100ce00748034d1f9cda0b1497086b71a4526e6074880d07ae0b149708227075a15ac0358cff07f2399434389b909862fc492e829f20e126e61138567216e26e42814cff99fe347c2e18c8b06d61a1c6748fe2901b03a486292d1101944765d18adb04022e2a406c56b0986203488e806b218a03a45f880af013a3ecc06f511da18a03a42b583f7101a33c4261806b01d22e8c56d911d099e151406f90570ace32047d9511da23a08345bd52f19e822e92862c56b098603a47128cf121894ba65db8b8b03fe2e52968cf5101bd39267248268910714b429588829a470f5c1d68cff1a3e4b446498c911ae2348a968c3d7044e416c67f800d26194afe0aa92dc95e72bcc0fd8b04a52b00f42824f7988be2fcc7bc8266a4ff09ac2d28264a4e331442b58b19248713045da522b83ca06146c350b7a16e0e4a900c011039a01fa8e7c2292641473625489da9c4f0eb41268e26a35733ac2de8fb11b0507c665886850b7a07c42845013a486237a7bdc3c505763dec91c4f438dc2404a654d20f19523d0a074c0e914c1469e22d801f08c145be1e083c30fb503a607488188b8b17142dc84609c8f133c28180470691344e0a38faa98d7408c26786551c8e4c3c210916e84ab0f1c1e0893281d346ac29780e904aa253a544c3c7078627a212ad1ab04aa31943968865147127761e083c3137d25f61ab8a388e5b1cb438f46e997ae2a7a2fcc6a10d2113862a58642898f12a447642559032095453044978576473212acd1304aa31ac7ca84a30ad623e42978a1115121ac42fc8ab1078e2e0458c85fd18fe2a7c44589dd0c5a421c0b8897d1d921ba426384970e8a1382544ca110a5e12a425191cf099e48045588a890cfa2aba544c52f078e2e04544887b214a469c4be4c6b84aa31ac7cac8f90a5e03a44a74cc39f2a419a635ca111a2609542b591ab2456330c2fcc6b10772133c2fc817118d5330e29792470d62330c551522b8a5e48ac923c5552463479c2b8522b8a5e473c2678ee724022acc51e83c11ed20d3c316922b20ce2a2a900c4cf1dce4afc51c888b07822e028e7caaf235f42a454f51ab84aa23e288ac555103943d629780e89c8f133c2a383b90c8e054c63f8e46a1a314b429788e4a18b4a0459f50358a5e14a44704ffb8a5223d27f8c5070a0605d46d54fcf94422af4843890e9eaf38641344daf82e2159c94a4d1399e215ac2618bb499e348c453c4cc3a35e421a512c4a90da1208e5128822994f007c3bf4c6b8d8236bc2a38ef6901b15ac40647eb8f6a421c3f54a258f7a1fc4854882a93bb19b43419270891f123c29249cb80520542322c3b90c8a4b42350c3b90b9e1a2498786a08e6f277404e801085cb089c9234295826a004212ac2e504aa0a546cb8177214e28940f28cea852b0b9409b82e504aa19b48db8565076e3f3c7f08a251e5e05ac0e68c51026a34ac2f3932101be0f8c678861106060a542ff872a8ddb195c34842e584aa3d5c17242fd8afe106a172c2e504aa159433686ed1f9d0b9612a82fd0ad631442608fcf05ca050439b8cc3084600e43fac45d08c21ab62e8841a85cb047c2b283b719c24c640a789b11986073400d84211fe231ac17286ad1faa344a33dc3550fe90c0e2bf8ffa85fb09543368f710302272c0bd83e5254a15941db856b1f9e329c8e7867b0b8233842248c7106060bf4348467b98a219ea7fdc5830b020ba46894fcf8ad63144406c4c5101a2ed27abc2430cda15942678503008e05140a183b70262353a688c55721e92896336856519ee141c26a8d108e6f0d9c39b49b19bee1172376c5070dda26c230ccd8b144a186233dc66d0cf63dc41f28fcf0ba211446358589204617fc9368f569f9f118c00d8d2b029e0c1c1c983030d21329e4e58ca70a0531ae23185d1161245dc7b7822b18d53cbe0ba816b1e5d3d2e15d885a9e6f01f4237473787be19fc1db81410e6e3834114818502fa00422fdc75d0bf53cbe0e68c9e952319c45484e8785d2161c0f7425584aa2062736cd97198e429a715c3c70ea63f3c3af4c6586ce3192376c50919ee108c98f86ec9c0f201440487490fd534460e686ec99ef146c7034ca78a361bb22fdc2dd0695)))) (q (q (q (ReplayFast.packedGroup 6 0x474447c4b39938e451c48e43f79d662ce41fb911c9c0312a43d641f1a35607c26edcd2b24010f2e1e592d29b9715149644d9d83463802698c35d21590cce1998d9c96332c6440c4d09861a403a658c3d5250509561e28254991701045524c6d8cd63bf2032c44b00c931ae01b917485f7322c11383d7058a0eb417d4c61878a3c1a611c19f23f92eee1d4915e839f14a40e749af87860f1c1e2891c910f0f0c1e2891a903b0f0c1e387e886070f0491140e981d20c0c59847cb8a5a2072181c303150d1a863a9875f248a44ca181c88b14c20c0c07486a1129e15ac55786c104870e741e285570a56221c47c87cb048605140aa8a1106ba3c1a3e5c3c50fc22a7c6368ec50f962842443c5571fae32a437992df153d20761ce91bc8d4303a41818a6109461ac44458a890a56253c55889e5103a23e4350899b0732476a350c54f110e0e5c5088145204644ac954930f0d423b2a443c9e515622a248ed481d8a56494454547e1929e1dc68a38a388dd31dc440e430386062a1a1a9c52f073646f2181c6e901d212a4530835300821f8440d83030f9d0d4e37480e914c226bc4e48edf258a221c51c8aaf14220d4c54f48878a56221a4d7c52b135e23e44f28aaf07360f0c7eb8b810e3e34c24d7c857111a20dc1e1839d1fae1c7c15b83ee8dd32984611888b0d622a24295856711f227941cd9229170234c44cd8a110e3e31ac37386e891870d5c65840e981d22792200c52f0a56230a074c0e90a562a1a074ca61111603a44d7894e87ff10041ff8e9e936f0d8494649af8aae15c44cac75f0e4e2a2a42cc2d706890c0e1e18302845708a4115846e8f97055479d451582322eec6ed8b8a85a31f2c3ef82d10fd111fe6848ea70bda145423f472d8566214a074c0e9150d0b462aa8d0881d303a453089950e5a0b4442b896f13ce1d4475387e10f2a27243938edf13ba216230cc3991fe90b460748a61132a1cb430c8aaf05a20f0c4e485730eaa1d7c62f87271d4e47844bc46198786213c4468303856617b493040e994c2265439680e921d23b7c18191370c3121668f089af236626da30ccedf139214ac443861910b215542b8875f0e4e47848d989fa8c332acc5098a3b06ba0e5c8b2430381d20edc0528edf13920f946b68dc518c22c5c0bd802700520c0c30c8e490b0a041c2ff8b2e9b0f155469cd28f0ae11cb64f2888b11f20f0c295839b17021cb4698c3c307da0d5c51c8c65142133fe8d98a3895170adc7ad4995984626524ecc3c31b0d26563588a610ace34c44ec8cff11da14bc5458e27132933fe47683c30a5e33fa698c6b114c234e42958d310a56372c45c88fd1c4f0e6415991269b9714ac9149247133d361e159904e9a7314ac3588a610ace2a2467f4d31918a491c4f44cff911623e45c08cff1a1f15545584cff8ae21d5450886e718d631366268a9e99630e6c8424887911a32844e48edf110e21a6434834f10c1221e43488611d4a221a611c56718451e2e1ce878a99434aac2a485671b26027c90c49c98ace04bc4e4809f012636c432981c09393159c0978141242e194c6d889c89847153c64f8ee105a2024c95e86531a9a135424491250d06141a397c52d0e5d0b4640c8b1900821f34020856b05a240ba4e4c1c5071e272490c423188da08c20eec02703b9303e3438508981b1a1c6c0467fa16e464a0c1c1830cfe4b3a0f4ceb303d12fbe5f782049373422c6ce433399d60ccc198850883d340ec0f489b88ce310842e786708083010440c4c01a02233b456947398c4e4c8a34fccb11a7119c633885ca8be71a7c2f9873897ef2e348cb8b9685f70bec1324befa1b634625e4c19516d5192e2cc864a8a1714642854b8f95fe33ac2304b3995b6496c5ca49b9a0763fdc96649b1845201fa3b7c039007a39d22f1c4a9141516b6135927f0bfd169e57e8c0d04022fba26bcc0d1832123e1018bee88a72ef45c681ff172d061622d818508c1093681981f983f2080c80641f996fe07d45c74185803e169a073cb7b01ce083c0fa8c0081cf308c0fc8bf6808303a435b83ad01ce089c97082c507ae010467f90df030a41c46978c91008600fc0ed85091a5a099a0c2c2c5044e0eb473d8ca0808303a4073818501aa0104645856707ae0b1497082270d6e0eb41b58687216e140c0e18fb320f202bc6078ca124fe324c8bb4041830a039c0748041044e0b1406b80d50ad6130458c8c8b1ea20eb43478fb3172a306c7c290db04c9039e07380df01ce03a47a890570942039c07483d9049a0eb422983f920ae42f41ec8567075a0dac1b88fb31f7e4cf403e8bf1216e123c135445381ce415c938824d0ad613046988bf0849b039c074824d006e037c82b8f5100c5093607483f701ce010435b80e101be415c76f8d9d049a3dac8088ad30ba22c2481181da849b15ac2608b192239039e02080e90d6e039c070824d08a63dac2d68f5106ea422c02c805f1b3a1cdc09585e30d121a1426b8b088bc71d9c70586910cb2253c55892811cc116b607486b701c2114c7b5824d01ce010493883ad1cca42046ce8185202a2ce40e490db007a142496c85ad1371114e12680e7008249c42b584c11632114c342845708a226c428444538982114c8458d9d25d1114e5e48d0e849b03a435b80e108a63dac0738041075a39946ce80f3040a49741268ad288a7) (ReplayFast.packedGroup 6 0x25f61e991be916f291c8a3895e909b154c5544759879e46fa11bc3c70db20e747e892e3046e3c2236cc71d2396413a367c529237905f633a83db07660d9c16e9311245635c40be864102820044189822d1a1112961e28f7e88ff14bc2ab91e70add0b461e2824387323dfa0cdc04d06b2066a074c0e9150d03f642687a71d9e20d2074c88b01d2129458c40e981d2090c35886b7094a03f47048dc5017e3b7c40c808b058225f436740fd8082262c401808b05a2298a074c4a516322ac407484a50a5615542b8875f0e4e2ee407e839924e6462c1ab87fa81fb2ee4074852b0aaa15c43af8727094a11fc4328041130103a62528b19048603a445b92c114ca090c25280e9116e2f7c63692750eb21b6407e4c6da582200a5efd2c10082262a45bc4a5008215ac05c8bdf116e022c84e48b797be129402080b901d215ac35d91e9116d2f7e07484a515b71aec403429799620a5c8d840e9894a090c074856b17be1304835804d15b52f7e02086050ad645ac8dc4bb99dbe090a252c2430ace463c07442439116129412180410ad631b45ef84a90d6213043028bb91a4f244c2f6896698db090c0208bdf18da14ac2ab84a90ae21d7c393899b1ad62982636c6b709492f7e1218b19094a090c020856b0d62130463644a584862f7c25284a90f8912965ef8969048601043e2852b0aaa15c43ac86d909492f7e1218b190486349c02088290a56155c5ef85709a4f155c29585710eb21b6412180411a4e03f44cd4e098082266a693c52b0aae15c412180411a4e1f3c1e9875f0e4e201c8b3904e9a4f15ac12184c100821aec636c60522d62ee25efc4a90eb21b6407e899e93ff0f6c69347e1876e0294163872b0bfe0edc11380a524fd180e1138bde8487090c4a74549819a034400842438a561f842ab82430a5603a41ed89ff078a3a1c9078e09153e266c75284cf028a15243238399077631b4508912506ba47840e586031dd21c7c7c9870d05ae0bca752caaf153e266c0a285ed18162842704cc731c122a7a743c9ff078a155c12180e90ea61d7c62d8727189606ec8f08155017e310433a931112f6399615e904e98830f6c1db8227014a31024ffc9ff14c138261db8227014a0b1c0a18bdf1cee1caa45ad27f2459090e4ff80e90486253c295855714c215bc1e285570ea61d543af8c5b0dce1c9c62591e102aa313c7328ea50cea38241a683671dda0e6445a4243929e27fc29580e90aae3a1c3588eb50ae22abc1218a609d6b155c3a987550ebe316c37387271a1629841e28c4b23c205546278a391e762332743c5570a5615bc2ab852b0ea61d5462d86e71a163ad41e281bb189e02fc46a8675212e3a1a75ac5570ea6316c685852b14461d54373875306f6239c7aa8c7314113ace8578387191d3a1e1ed82c70ea61d543af8c5b06f61b9c3938e87078a312c8f08155189e4a9c4684e878dce239c5398f55191e0ec45044e65878a478446649ff81d20f5c16489ff075e472473286bb06e23a1c759894e9d0f0b247434eb38aae28e46858efd0de53a1e11382da93ff27fc07482c91d0e1aec4b34e878d6e3a1c35d8ac49d0f23e435d855707ae3acc62d90af1a160e447438a489d6714ac3728f551caa287497089a89d4b1d4c62d8d0b14713a7e3a9875518b61b9c6858e9e93ff03a447c82c9129e0ea436b86b707ae155c4ff89ab172a42bc8308391130a3a1e1b58e3e972b0ea42958ff893ff1adc8468ab092df1d4c3aa8c5b0dce342c383cf5513fd0bee04082fa8dd73a5493f42818792078414046c9a0a6004234fc4a90fc91a6e2f68ac484970e9c2f68e55011a1b94375869b0e2a1c1c12544a581fa244a16dc3af014a438c5ef400380060b6c36441e9875a03ee1658e6481d32a1c07480fb0d6e2ac207dc0fb1d0e2abc1d385ed23ad03ee07d84a903d211fe02087ce83d303ec25180e9094a222c4cd82cb08fe0f642b38e252036070c065817b03d2194a23fc2cb075a14ac73287e083d33a5402e811a81f73a1c07d869f03d2022c4f382d18a5611fa0f4c0fb03d2010474380e90d6e0b4234fc0fb03d201044b740fb83d23a1c07480fb0d3e1adc5ca8eb515892e5635b804113551a7e07d86b7105103ee020852b0aaa15c43aa8c5f0d3e1b447d98567133614ac2b887590db20ad404580fa8d3f209c75387d285a30b443f343f792d63a9c48b41e99d4a03a41fb83af03d22e54743891907b2159c7128edf0196070c4e491310ca605ec02e809f036e146c670869f1d6649748e44eb38596041c3028b2e87ef07a45ca8ea501d224641ec85671c4a3b7c06581c30ca60174759810707ed3ace74381e91d6627cc463927713d507a65ca80e903d2253c7128edf020e040c1fb41e981d21adc5ca894f01c207a2759cea501d23a1c5ca894f07b2159c0e18e250196194c02e8edf099e1a7c92e83f9075a266c47c86d7155d07a61ec8edf03d23aca7dfc55512a53ece4b38ea7122525de4fb8ea712ed2e565ca89e49f0b26d481288c6972b14ac2ab85710ea6316c07483cf037205544458d0b147219d41b5908884eb2e5413c82749d4b15ac7524f079e8e22c277ecc5f1d972abc753899a8a2b236c8a3884084eb02fc5ca82750a293ace5cb8b8d04ee2f02752c4bd17693a7e46d8e55131103ee07d80bf20793a1e35d80e89ceb39544cd4e279422)) (q (ReplayFast.packedGroup 6 0xec40e886e7115a3f9c64782c70f8919e647c852b0aa615bc3aa8fd71c4d186629585530ade1d5462f923b0c5a1d7c39386190cf2074667f926306ce07447d646798a56154c2b787550ebe1c9c3738f850786478450846198a56154c2b7875f0e4e1d4c62d8fc71d9d17ee8a78ab88bbb44bc47243f793322a9c36b88f686f31a3c5f241d38eb224e20e8c3b11eca08a41ef82dd1faa074c0e8867920be3dc42fd8484863f298435b809283670b044d54159845a27fa07dc54f07661772049c0fb012612a46658572812705641bc80fb0a5603a404981b31552154c2b787530eae1d7c62d86e10e4e3f1c18f83f70e0e1f5c30c87fe8e0f0f840698711037d0fde48b861912650c7e2a9856f0ebe1c9c89b83f706ae0c7a1fbc98913b2271a18fc5530ade1d5c37091bd073226240af8198836714ac18f81b30e0e20a411383f7058e46fc4b4872187c231b2383c31f0e0e2a943e787e88e0f02941fb8553237e15bc3ab875f0dc21c9c3838141025e485c388c15506c206621fbc0a5148e22dc1ab8e73158605048d9812f0e423d0c90b41b3863e29540d9431f877e0f0489b82550ffe089c1638c6c836714ac0d98553237a0e741cb8a211ce61fc20d9c815143639cc8748ac31a622ad2049c15906f203ec29580e9036620740498aa90aa615bc3a987550ebe316c62f87271f8e0fdc18f87d687ef0b741ed83b31ae21c441fb854f06ce2282388c0d3231e4acc8fd85190a4205e42c78fba812706cc2958aa90aa615bc3a987550ebe316c62f87271f8e1c4404987d713b21fa2049d2b31166327c0498fba91672a2c4bb481d81d203ec1bc8159036614ac55485530ade1d4c3af8c5b0e4e3f1c40e87f123ea1f5a40ec81d12d2034c5ef82af1eb520764f483c313b247844bf4711922e276448e41b38a562aa42a9856f0ea61d7c62d87271f8e06cc414871118e61c1a388c3b702824acc0978d2b1ec91c1e545891c83672aa429585530ade1d4c62d8fc7036620a462080d312d106ce554852b0aa615bc3af872703661fc440e91e0836728548f083c31ce643a44fb8d3113dd05661bc80fb02b212a42b987550dce3f9c47e415981d203ec1bc81590a562aa42a9856f0ebe1c9c0d988c1063f0af47ad41b386f203ec0748159155214ac2a9856f0eaa1b9c1bc8e551355056629581590e0e2b042a9856f0ea61d7c62d87110e4e3f1c3e781b30f7a22c446488db044e0f8406982c706ae0f040af82a3210a077c18f41b38ade1d5437383b1073606cc5eb80811166232c1df83c1226e09543ff8a43044e034c16386551f0622d2465c39b167122ce1cd856f0eaa0ec459c83c1226e1ffc52682c7191d1f3e2a988ca8e0f29543e785530ade1d5437388b307821c1c46d48b38ade1d7c39391e1237a0e6c46847cfa5f21f3a0acc52b11660b7455485530ade1d4c3aa8c5b0dce3f1c4658c4f1162056446448cb932a15ba164c2dd07ba42fc11483b11faa0b22459caa911fa14ac2a9856f0eaa1b9c7aa8a148f9f286c5c0890886f303ec70483788e7f0f9c791437981f634041bc852b1e7e1d7c39383c71cca1f3a1bcc0fb0a561cfc30b8663147203ec2958f3f0ebe1c9c1e38e6506f1228632090748bbb19242ee912a86f3232c16e80fb1a021cfc450852b1e7e1d7c393897d078e3a94774836107da0fc41ce82af122a0de44ba48a18a563cfc3af87270c2e198c1e388a11cca2602450c52b1e7e1d7c39383c71cca0b742958f3f0eaa1b9c30b865912fa3a944d383b50c920d9c83981af114222cc6eb92d71ec93a9629589951e7d269e2958f3f0ebe1c9c077836123151cfe68080fb01d2269c75a899907321cfc8c549a781f603a475289a71d6b1c9438d8eb4934f232c07d80e905ba269c774c54f18af19241b39074934f14ac1e38e65078e155462b89a69d4b3a9438f86e7120a39544d24d0181f603a46808aa50a56185c74fc6631471340674f88cb01f614ac79f875f0e4e34046398e7315161f92767ca8b123534062958f3f0ebe1c9c54583611a0231cc4634eb58a563cfa752c3612296241274fc56b01f60f9c3604e879e56375a465c0fb1196382693a8ccb8ebe1c9c658c36123e1232e07d8cb119961fbc4658e09073225e2465ce731c120e6c4654e098aaa14ac1e38b3899970f1c2aa852b06ba0e5c8de4cb181f614ac79f875f0e4e3254509852b078e155462bc39d16730d848de4383872e0af40e5824707060bca2eecf6506ce17746658fac92df334c0a7451582be066a07dc0fb0a2913d633184f48a2b2064254856b248511ce23984dc85f71d4c0f4c7971cae28e207dcab114c207a407480fb0a5628e41e682fb154903ee07d85550a5615bc3aa8c5f0d763b2a1bcc0d317bd0bee3318f3281f70ebc07d42c986ce19247e990731e22417c70641e9859232c40f48a650a56154c2b787550dce0f644868f551caa287c4d583ab059648da0f4ccb114c2154c295856f0ea61e5c72b8a3911f214ac2a9856f0eaa1b9c72a81e913350b260748e09158229c488082c912d214ac2b787550dce46fc3ac85151d3e25bc1bc8b3905f606ca164d10112d214ac2b787550dce1d644fa890d05923d5462b8a1e9c1332c4295897d129d32c60748aa497bf0f740e281bf0a322f7a636c0d320ba47ea5efd2b3256a05e43b98c69003604425dcce571445) (ReplayFast.packedGroup 6 0x1a7c42a4879850218ec0d884010fda04dc16486b110f20e6c3dc487999161fec41488639cae1e843938932880306c4645863b0502218c4d981371f6a0b2435891cd080244dc4e1885513e9218e50883c3191604dc7da82c90d62218c48688f1098e28e4295885490c7218c9448a9890c70e6c9448497209228c20d8c1b10fca06c414087ed026e1ee41e183e70f9a454a42ac6631e6106c631d8281036226cc09b88c712e614bc04383c70d6227d20d8c281142206c4383c13711f106c629781b1133518ee31d828113661f9438387ff191627cc4e183c105860e7429685531a051ffe1d8837307ba0b748dd8fd31faa3c42383c7e513e625cc2968137118e021c1e383c113ea3cf44e1463b8c76322c38387ed0aa60f0c15d91c514391c1e31d8281026e1c1c41387b90e7e1ffc3fd839d1e8e1c7c4994707857618ec645855307864714557463b90322844140813701de125c38f86e713363b0c47c44ab81de2404681432587322152140c88b064a1ccc1408a110a960d9c16e86491f6a41d2140c28109560c922c8c52f24a512ae5098c65154a279c4ca904d1e722a840a288fa864b0a045088aaf076a0f9c399854b1f6a1ac43e684ab138627d4624855509ea1c94552871b0ace483c19289ea89571644392871b09562a9451c84f5156112ae2a58567064a12aa2c8cc4913b22612255cab10aaa0a0e9078a9e85030a041ce852d0506218c3d6885b18ca3d2c7b683c3154a341c38f8725094638042558c5f0e36220443c904d01ea2242141c28105061f9431d89b485070e7429683c305061fbc6328aa50aa61f3c3aa8d0318be3bec383923a85070f0c29682bb1eda2f64930871d0e4a1e5c384871b0f9e16445528c8b18ca40ec2b3897b143e02fc3578609050518ee2968c65154a332c3e74281911628e43068aa50c762c5c30489e523661c74384860d19160a044cd463b87ce1a4c791460d8aa60f041ce852d06ae46f22c8c5910aaa1a9c8d2920f0c1a182c31d439f878a474a17acfc91c7d08e616c839f0e3e08e438682f48e2b04b405142398e3a1c7c38a8c5f04710aae3a486370555326e6bb857f19353ace1bf870e9d4b05a48504ea3874618dc2998ea509923a8a6e5c4071a1a11a424d85a11b953a9631b8fa49d0f0024002819099bb00fc66e8f1e96a32d445874e798052105a73acd8f230939be02381889c4f001c7854e0980ba015c00849c7873a0d744e34dd7823e349245bcfa9116d08ae11585249bab01140d34daf859637526cdced9025636c2270d13d09c134c629a83a52369340676d92b319ff032c4cc4a4786da291a64bcfad055908be1178c96996f152c62b4c7180c212dc08945018a021a42636c5f709c1091e10f89d91e06091a62bc2dd18ad16a61ab876083bb0eec2a785a903b931061b283dd25dd2f7e03081a6967336bc76c4ac387220b8491643eda4920fb255ac2c7044e39e2390c2c7044e1c82554c0a51b62485c0b68dda951701540d34761878e1d8252bc69d208929561b692bb034d291e0bb81a6863714e418d4a21857a439248ac39b1229286e1cd8927035d27a61ad86da8e4347ac39049c78a6e3a32357c3df0d5d269e02a8010933304ac09d80108dd719bc1f182c7044e495c1a28f6f07120b8c3754989a0323a9a4bfc2af02351cb63968872905f0d6c4174977858649a24bace9504d125b6946871d1d661c7a499c3c3056e49a2493c3c70dca1b9c9228fd8923b0e2c1168f8a8117022c2134773876604bc3b981b6922b421c1ad8d9a8643198c190490985660d3c16c8f0491a33d8444b48cb869e0f2a45bce1d04d91e962158d6312d9022e908808a865f089c1ed832e8117170466382a681131e94045808910591e963d1808d0f490fce04480bf07e522d62cc85ff0b0a3bfa459c1cd197d0a6e14d8f5491430f942b48d6d20363ddc7dd481d9ada37140bc81411b611ffe3378f712016170c16e83df18e113d62aa83cd0cc613d42888f328e6b14bc4be473381262a1a383c62d03a113d672b815f09e900be26487cf0eaa1d0c26e87570dc21d4c3a391390cb2197c706873502aa1ccc906802f032d0fde684822d00210cee01090fe863f4acc95092b483a30ec41ee836705ba41cc1898fd51fa634247888e86812703a404981d106760c7c552852b0f9e1d5462f92a51d950c7e074831f0a562a943e7875318b60fda19dc52b01d20cec392871b0f9e2a9219dc0e901260c7c0e8833b254a15a41db852b154a154c2b7875518be1c1c1728aaf076e14ac67f90c918e60b8c2f287ff0e560abc30183f08fff02ac04c905f14ad1c1e29585530ade1c1c3af47f18576209a301c35d14210cee0e8831f012603a430187e1014a327c19d47e18ad6130458c8bb48c071c7462d8aa507ef3f1c4a7433b814a0edc2958aa50aa615bc3a9875518b6317c7e38a8b12360b9416387e10c061cac3088cb70bca0fdc06880cd21920cec49385ef12610fde16383df188203441fb47cf8aa615ba388c2bd12251c1e3938a8b13c90fde11383b70c0603340138cd30021074604986b111f2074407483f71e721d543738e7483a3024c35881d0890b0f947dc84848cf3008c737461987ca089c7e182c701a631cc24292e50545074618f809301d22a94557852b0aa615bc3a98c5b1f8e1d7c393875518be48ec31686190cf2))) (q (q (ReplayFast.packedGroup 6 0x73c123c54f18ad073e4f281cf079e1ac41b182471086051431448438a521442314c86b16e22252123c9e5039e0f3c35883630aa61d6479a81450a52316c37c871d0f3e091c157862918ba413c4c14629977229aa123c36313ca073c1e78f3502ba1bd4370800309da062c5aa909f0426065a0e7c54f0d62192489585e5076a0d8c4f280030f2605140e782dd06ce0c4c0e48939048e244a0e7c00313ca1e4c3148553039d18a63c986290d3e28e41ab8f9d18911a7e49584f5127918a60af8a388a233b140b28a38829b0f3c2a984ed0eb205742888629029a0d3432c8e0d197a338a0e7c8451086211c1e181ce86c72a9434f836311561aec09f81371202155c47c8707155d1b463aa86e722590d8e34f88ab06c61b424d3c1b91a16055496e8a4886c703a465286b7133e14b42ab856f0ea61d541b18a39228e222a1b1c3d505ba0d8c71f8f4711f9267e35d8aae8da31a7c4f280030d7603a42b580df134e267c96d8cf109861b4459f80c3227d1b463688818934f05144cfca01132b43c440c495780b6269a483d21b034d22ae001894e90ff1ccc43f48978a5a14bc45748678a5e14a4455469f8d3e2a92427c733112d1a7e4f2884f14c2219c1e1869f11f1219e09b80e8909f000c4f28a61129e219c00189e514c2253c4838145140204dc0a28aaf073a155c1e1884f1d8a476c3af81550e4e2ac44458f3b1fea28e2483c14513ca3ed454f8529056e35641cc899a918b4a0440c48c3a2d6411a450c52d0a52255a43dc0a904d121e62978ffa90cf23e41e7855710f1213e90792af15711e4e49c82b312250f2e1aa83ca8e330e7429682bd1ab11c262968707a51e15ba367cf41204119861cc86ce8cbb0b741b38a568c77059456446338a5a4772001c00313c90c7e18f92ab026206fc80481128b8b04d41db81290c3a406c99e873907263dc46c58e2c8007000c508457d9e520f6669e8c86866745fc5b9431d8ece378c57f43178eaa4132122c6b714c1000e12286b700050ad676988f881f72bfc3b38f7521b5020e47a8ed3132d000e07d80030106298455883d10aaa0c5c0aa8f51027e0ad43528aa50f3a1b3463a8a9e862f321c06580cf13310ad66208e9f1ea22a92041c0030e0e091455888191ea22a9435d8083155d091607d8a6083371714340408387a214bc7998cf50cb6197c3058718800703ec31d800311f2020c652881c810b21ec753884e810721c4399926b11bd000e31d80fb14c21aec1ec887107b21ccc43388df0c66200c0a28a6918ca01041e8855514c6288c52d898b241e087c1d3913919ea1d4c3aa875723ae198432e86090c161c2462f86e10bd644d42be8003033602fc3c94003856a087c0978141000602fc13f8317063a0662001c38f0c5a1c141d382b5043e13b40018245039244a416683331689000e040808501061e1c008802d0005066e6328a230ace071c0aa819a8c672a9453184f50a5a1f3c3aa8743028a288c52d83dd06ce3264017c3d10a5a33d430591390cb618cc017486794ca0f6644583ab0e662ac447c88571f322a941ec84f51471216e42b80e887b30f641b1901d1da9215e2a69287036d21467a38a6e8c7703ec31d88378d7629823ecce5710cd18ee3ec80fb1562298431d8aaf0aaa32a454f463b955e18ec0998e25028e36c23ecc7d9103b1ccc44547198aaa14bc2b787550dce3b4c813881c899b1c6438b84cd08ce374a40ec5550a5e15bc3aa8c5f19ea0ea48eb930b0d2d1f6655887d9103a3ed44cd47d995621f6440ec5551da620623eccaaf1336010431d4703874a14bc79c86779e8a1d52208c411081e19da07dc0fb1421199e72581350252147455441b1819e032c65c40fb81f606c4381881d106e04dc33387d9118920de399885a903b1004074470381f606c49358703118a2074333c3e50ad2199a40ec4010fb331044f08f390ea61e5c4fa8e5713851c0e0d880fb0e0649ac462470381f61c0c8f38f3913c11c0e07d8edf189e1b9c38f8857118626fa255ce5510a103ee0d880fb0d6215a41f284ab0ccf371480d8cfe895712ac07487d90e66162441b873301d20f0c44b8667110112ae255870318a223e23efc3c322a512ae25580e90fb21ccc3ef88368fb3207445044aba4d61f644ca83c3111212ac66f87250e3624cc95744ab920e154c25592b111f526563ec89c911f1222615988bc8fb31f6444489338aa62a92444c3c310f30adc2c847e9856626a23ecc56918ca19b458b87d9153e222c1e18e8122a60d5c15989848fb712dc0678db101464c123ecccd925b6391c6d58d808e7f154c44440fb83621cfc07d87031ce623e2381c3c30d3f0adc8a940fb81f604dc34f88fd0d3e1c0a3b1ca391cae241234fcd01026e1d8c45c84010d3d1d8e4cd8555073614bc1e182b31a051a7e1cc876281f703ec34f87031d7223f2381c3c30fb2267a07dc7db0c921fa439980e9107a03ec8928c9f0bca02044298be9112e28e45ce87028fd33ae447c47df83520f0c1f3873317f61cb418d88808fb70f0c4cd87d98566454a3b1c8f710c6235234fc7331139199e2a982b7073614bc18d8e8b08f6341231dc52f154a4a3c3e745898e662232200c13b1b350b261cc88b8850301f429284d90b0e1624333876283630a0431d81b11916100443c87d9026e3ed416486b1227e1f7c8b787db0fd2) (ReplayFast.packedGroup 6 0x31cc14640b385d600bc0428021028e02cc320856b1b8a0b82059c2eb005e02140108c73028e028e320828c811314bc2958834810b2074175802f07c20b7c0448085203e0a24183408581121a3c04280a305d600bc2b5817e81470bac01783e10042193c04280b305be02241b383f7028e19547898b7d23f62ef46ce821115b9022604282eb005e471c175802f0042193c04280a30166022406983e10ad60dc407d80fd07ee393c77f84e10d810fde2a284072292454428f8c7686e31b043ec86548147051c05142df810a0bac01791c705d600bc042856b01120b7c36041818aaa21320bfc0890d81028e06982dd026605fc05180108167051c0c0408986e24852042c089016603a439987a711062a942a98084816700840a2848505aa0084175802f0266051c7d58dc505d600bc010856b06e2051c2cd864f01120eac0998fab07ee0f8481e92b70a423ddc0c680b3008a42e482283910b41121624285f68c8304cc7d545f785d600bc010856b028e022409992350d81166e1f0856702663eac34f8cd887ef0eac1f082dd02fe0c4c83983f6890b0bac01783710ec5022635d82d5004205142b582df01d21ccc3d384c10e7e022216fc0210caa0ed4175802f07c20b7c0998393045a41ec3478147256e004475580451a310b7e1da86510caa0f8416f8d131585071e66482ac81131ccc044412587c20a8c2e183b50726049424281c70c2a14648c4912a851b089c14645058df63642010c02110390c0621d8c38852f084c10b8ba6851b0f8482e81be8303034c1f09041030205ec96680a38146073a07dc3910716166c7d0402185d600bc2b5802118e60b741b3817f1f3203ec65b86c10ad23714805829f0d5d03ee1b382dd07c20eac6b8864120e602f414b81be80430bac01780210ad21adc8e38dc51ada1ca414680fb0d1e1cb416a8bee81f70084175802f238e35b42b48729051a371435b83e10e5a0b5407d91a31ffe18446c28ad3180237f4584902324a90a361f0804124cd0086175802f004247ec93591a924aa02f2010c2eb005e15ac01082e105aa0dc414642e19f6a0b14360428d85d600bc83582e105d600bc1f08021060217dc0df828d0a0917de92a8dfd0f26130e0228ad286030bac01782d526763894146802715a50b86175802f07c200841709081060206fc95b828d003a0932180c2d521ba00e471290db051a0932170c2eb005e0f84010830105c206fa180c0210bee0bac01783e105aa1aec1d584c3060241141c882df24aa04947d585a1993a0ab2180c2eb005e0f8435d83ab0b4235c41808d5c89870084175802f0bee4954261879301ae19ea3c9cf990179130e2b584c319e2443233dc2eb005e0f840e285210a323ddc92a867b0812127c0598f99008a404233dd25503b235722fbc2eb005e0b5471282e1851a4042010c2eb005e0f842b5802106e21a3c360854b22560b840df85f70ce3006c25045f78cf6351410242e18a9644ac2fb85f11bee0bac01782e101ae19ec3c98d951e4e35d481186710b151e4e66382048cf715ac7d384c30f250b86175802f07c215ac0e2856721ba16247d384c319e235d402292e880430bac01783e10ad634a436083b50a963ed48958a570be217dc1c882e10b1600842de85b7054900862b582eb005e34a436083e10a9644ac7da83b514ae17dc56182df1f56006c1c885f105c2162c37d856b05d600bc69480211086130c678918517e22e8c33d8800908715ac175802f1a521b042a58fa722551f6632483b514ae1a441c882e11a5a1a042e382ac81fb173c72785bd055902e63ec8876811302e407e8089164d1d6e5b584f1186d0e961d2875a8c53128c6868cf08b1332cc31482a6810b15c43aa8c5f010a16223d3ce0110ba1e9a242c39105ba1212248c119092204423f4cc3509e22d9a3c9ccf117691d8e1d583e107f110462678545232611a4208472d853e3fb47c6469f88d64b32314c2a3192632442e08dce864b0b1c11383b11de5073e1168786829b160c2bf8680805f00bc44540ef8a5a14bc41f402f86c603bc4f28003005e073c1ea814c839f0f3c3ac8f350df21e7c294852f0a5a1aec35b81cf09da05143b1890e839f2af45b88a40805f03bc00189e506c6073c35b86bb09da00bc0a29039112e19643e7896722723c1c3aa402f8d6e0f5435d837109da22844b3802f05ba0dc47e983d507563f547889038805f25544b487cf0eaa317c489802f2269073e077800306c61adc49784f512d103be1b189e5000603bc19281cf10e2212444d81d3856e18ca0e7c1d3039e18a43ac847f0cbb14b447d4629912e1f3c456928f12cd074e0e790d103a50c9644580ef1f6a1cca0e7cc510e6503be1b189e50006073c19286290e5a21cc1e180ef07de1c7c373883d18de226a314c3250c5214b4297889721a222fc3f483cf22123f1a314c7590c510c9632e869f0e5a19741e78873064a051444843258aa614a4681863306491a7e0a283cf1e6a316c3a9871d0eb241342968a6913b2268a32ec629028a2282314c7930f9e1d7c39390ef1271073e1b1855313ca000c35881cf0c520f3c32e872d107a1644439465d879e19241da873302ba3cd47cd8ec50df214bc3cf865d0aa613b43b188e711b6222462e46298c920ed43c988490e6618a432e8f9a8c53154c34f83c30b2222c427a88a2839f)) (q (ReplayFast.packedGroup 6 0x2c048d88e3f06de1ef47a3882a86df2a2c6e842e185d6028c1b189e5079e1442143c0a313ca0f3c17082871e760554762428785c20ad479182b505d605fc1b980a306c604fc14383d505ba1d4c3aa8e3f135a3d1c46042e185d6028c4f28363079e3b140b28984856b05fc09b817f056a04fc43c42b5856a1aec17580a306c627942a9856f0eaa1d7c373872713b244b447142b591720bac05183630aa615bc3aa86e70d76313c4c740a382fe04fc05140fb926225ac72b895c81a73ecc4a340a382fe04dc051836f056a1ac405188b902fe0ad424280a30d76262c4d58981074a1c741aa87848147034c17088ad01a60b8443382b50756034c0bf84850d6203ec4a380a3220215bc3a9879712b625a472b892e81f7395437389690eaa3f6a051c17f2046034c24286b104aa19241b983b501463e6c2f8858b25b21a442db85bd01f641141c682a5055e0e421d5c2e1056a034c35d893687233efc2c842e191f20e4417082b502fe12141fb8a3f07562aea242c373076a05621fbc3c5073234c415e83ee875714bc1d286e522590e9629786ce872320dc15a42e18d620ad615a82e106df034c48842e1856a22e4170890107490b962ab86770add0b864ce82b585c20ad4172890a856b240415a817f06de1ee4754871911c50dbe2ab83198da215ba172c2e5155e2eec53083c51cc90b9615a817f1d52206215ac2b511720ad41708557120215bc3aa875302fe0dcc87a831905ca2a941b782dd07220f6c71f899287230b741eb8f471c7e26b21b7c5570ade1d4c62d8f6113090b9618c82e1056a155c480856f0ea605fc1b982e5074a261c97889ac86330b8415a90f506310ad6170855705690c6635b898a861f09541f742e58cea18ba170c0d3129d0a1e79c904d117509960b28c60848732ac0f785bd08c102ce65580b303dd056616e902d02b226620e3c03f1fc903f62ab8fbe81a705fc132837323f605b48c7851923d6471c1f08ed701a6090c324912b20ea0e443ec80fd03de071a121c265238e090a132c17f04ca035e06b8dc484cb0994121c2431e4509be187826e84cb1f8412183b50c923e6c051817f06e60f8483d82d51586035e06a80d71331090e1f0817f06de322479686b702fe04dc1f083ab02fe3aa47a882431f061aec1b7813f12022ac413288d502fe04fc35d8f51154a29247a38755209a28d2132caa50cc60f347988bc5094633c434286810b8e132c6f4824c84870f84644822d050e06fc0b6899882ff222c010c24305d600bc63982eb005e090c39982e102fe3144010417f87c63f0c1d8817f05c9008601082eb005e090c9708319191601040c58265055e119c44b87cf0eae1d7c37087271eb624ac28a87c084cb008412180410316322c175802f25c20c6417083b104ca02041fb846782ba2d6a1fbc8970f9e1d5437383f7223622bc30688a284cb0f8c1d882271a1209921fbc8a5191e24ea0bfc3b1044e0b1c0548289064a09ac93f817f00210c6635882e18e66090c7da82eb005e4b8479142d18ade1d4c62d83d319ea3ccc786906d0baa16cc32d84ef0e2e374c0398466833b41440ce42438486222a123c4691611090e121856b05c204bc25581410766091c175802f05a214b48a3831914710b4612182e1025e051425581410766091c1fb82d1228e29221fbc2eb005e15ac18cc9ff045a00440f2900b0d810b462ab852914d2268c1688a4085c3222c2558243048e00841708aa502ba0fdc296897d0f9e451c3a98a390e8e051435b831915750fde1fb814514010fde4be86b715890c669768c7485c3090c255824705d600bc0a2817d14021dc2121c24700420bac01782e1048603bc4248853107a226c43983a7078a1b6462d8c4b02aa0fdc44e8f3b10da23443368bc517760c6477643f7878a1b6411b848510d9090e170824704860fdc270852d0a96241447183c5237d152e270847f06e229b21fbc0210486091c1fb424385c2091c175802f0956155c270854b117a238c1d382430cea4c440aa836118c1152e296855708fe214468d44e1921611fc53744ab8042253a242c3db05ba477a170c88b00421adc12382e107ee1214255890d06e22b02255c52d12fa2a92242cabf12161cd456243f792ce22b44ad8371a51e3ce2170c0210d6e091c170855706e22b14384890c86e3008412386b705c20f4c1b8852d228e3b1495f8a38874b155c38343718aae242c4d489a70de61b9c1d242e1912e259c45689690aaa1c1a123c02105c203a439983f70d62091c4278a3906e221221fbc2e10e66008435d8849110221cc429883d078a28821b8cb7111390b86445854b18ae1aec35882e1028a0dc42ab83f71472056c1ab86aa87ef288c2ab923d18b61d4c9078a5a86e300840a2893704aa28e41ab8969122625542aa866085c30b842a58c570d76090c4718a270a5e451a121c55708fe0f1451c824311790b8635880211f7e152c62b86bb0d62008449c88ad125e09541ab835285bf03a443f84ab10750a362978ed103590a2611680cd08d6025c03f4211896e34320bfc0d11585051e2a992fc824b32ac80080b38b8e1422051c57f0b0231b2042c5750c2900862b582eb005e008404280b30e66028c16387a72485028e074856b0146034c30c8e5118e6089c97081250d81028e639814701ae03547dd83b1044e448477980a2828f) (ReplayFast.packedGroup 6 0x431c16b8393046618a403b91048c93207c16089a08423084423586488d5f14a454f46a980821cb2333c7eb1009060e0c189de8c93101c0988e09264a32ea208c9511f022a9a17bc56519b210448a8862d05ed18de534813921a118664858b21157d17f647887b9118e18fc456458f994a06b22c1c5530aaa22622a5d151217112f601c81888923072c3e843f9872e0d747bd4353872e0d6c16183e884af095c0ed858322d10c7e2148e35008606fa181cdb303810bd65e7842905c3010c08842db822a222a168c78d070e029c18f427b9d7206b20ddcc5b0f2e0bd40dd827b1d5d0ad6867834d0cc109f61b7883084eb15a435741ad903a045639682db0a5e028416583ad06ea0fe41df81ad0152045413a84a3022e02fc77742758e5a028416583ad0d6e1c0c1ba83f904ea27943b08f7305b604541df852f1a22038413e427585b6045439680a105960eb41ba83f9071e06b4054826b077e14bc248811b017e347a0d6c72d01420b2c1d6837507f20efc73e86b705b614bc07e811504ea01840d3815503721bcc62d86e70ea606b431b857084eb0454050872d05960eb41ba83f9077e15ac381876105b614bc25e8b3104ea279208ac72d01420b2c1d68e7d129d02860508a60819f0d6c50f40a181420b6c39682e1019e02a43588303058e0ad425182d1022a06a630c86f2822b0f8c11382c7078a155c62581bb02aa02fc08a8e96819f06a40674115822a0154375900285c31cb42b58303058e089c1708303014206a62ab82db0a5e479c0d485708607033c05042e19cce1b02168c3c505b60e6c2ab852f069a43cc7608b02856b155c16d852f246106a616d8b3100c20f1439682c70b1e199c1aa8a3918e62842067c3c505b6454c15b89e48143253c39680a10e7e033c16881a91b8a35b406582b51b650b4605082db0e5a0b1c15787df13c906a62b586c1019f1cb416382af05b61ac40678a60830300a476e40cf863244dc8a940a181421cb4390894e814306044a7872d0e7e37146b691b71f7a1ac406580cf02ce36cc74a805b023602840d442b5827a296c32482da83530b842518cb914c6499452d40a180b624cc18181a90141060639681810ad61b0405485fd18fe388413441818e5a0604175873f129d06064a7818114c20c6403091370352343c05041a9a3ce0b6a0c0c2db03521cb42a58b3103020d4c18c82db0a5e0b443cb82b514c90d4e396873f05b60c6489b818106a60d3c51c43c99376274c1e48a2a8a972ce476b8ed90ace06c428d852309aa0e1c1c780cf0a963a5486540a185b614bc39685710946046408d80cb010202846d990eb1605199e1e2835b0b1d18de04084a302350bb63548ff084eb09d468842db8e5a0bb447c82cb026e0dd48e4838f05b50bb639688f91d3604dc739813905da299c5038a6f17961e42176c8f90e5a02947258527027239cc55a81371d36199c50883c513ca2abc54f82ed0c6e128c4bf903e8ccf23e43968e4b0a4e04e473981370cce3a6c49286cf12ce25544ad86371ed21e2a176c52d078a155c1cb90f722c215c413987550ebe1b1462f87271fe60bb477640f5894603d23c8ca6d0f160d4491f478b948e28e2143c663050d05661b2815885570e8415547859c3e22da3bac3db1d790b6e16582da8123002c0484771875e216a327c3c50c9d0c96050832481131ccc0444763875e215a3b0c3ad1b5d1ca611a87288043064c010402f85d600ba1b1c2eb06c5024e23880928e67064c39947478786476a2c7c39b18210246007858e811f12e4748400181220004047473f8e42000a39ac4a91d9a409a396c729133519f6251867d16311ca605181d51422072c5be4719a43a318c008470999220a9234fcc5f0d3d0ba61748f928e0f0dd40d3470386ea3ab236fc1cb057e0b545ea460f8c1e299a368c5ed14dd19862aa86608d9f259c4aa8bcb12491aae8268a8e8c1f2f2c53745d78bae183c36f87748d3f25e43a489968d030b0c1f7467b954618dc50a4677a09a2a7a330c3c7237919563478b7e8ca324a44f489588c9f0f4c1e789d28c9342a45314641823e054231fc52b144918be46c874911ad12ae25484aa8c333d1c55745f78d622aba2f8cf4d153117ae297852b114d177629788f88b430d6c7b34265869e09922cdc35b1dd915b635889f287070d6c1c1454b9a9a054228ac36d19a20f6c75280108a231a0c31f8f7089c3103c7b744aba27615c218cd1eb06da0c620d8c1b11db10c8e1cb8322890b0d3c3c543f7963215b21dac135260e059c97a8db287574b2c86b8043181d0e961e183c711910e464738e5711a50c661ee8318871b00a424c436f9cae314c2f74323869e1d8218cc16f034e359402d82e325710b862a98a5c85a31d4c2b642b59772297205dce8717da333c05d42878646395a124ce570fed05961d3869301a6251c3c885ed1c7a0922051c28702ca0bac0518363000605fc09b870311590a1e0b282eb0146000c489416582fe04dc15a817f02ca04fc480416585c20b4414382eb014627941e783630aa63b142b7815502ca1d7c79d872713b2288a170c6b705a30a1c15a82eb014627941b182e10aa615bc3aa875f18be1c9c4ec831911ca239c2ee83a723ae17ac16843198aa60c62170c2b501460b841ea82dd05d627941e7817f06e60d8c2a990f11d8a15bc0aa87530eaa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd4481427385ae421a108c211004e06b43548841110a1ebc2c184aa8423009c297852b11e5030e2a98027035a239c883828c805f253c4f280c3042204540178a11048b14bc1d082e4842323e413980c3022a00bc0d6824505b609d4552821114220f3c1cb835d04f729e402986e284eb04540178f81142109ce0ac80c3022a00bc12282db1422155c1ae86a1050509162c78a608423029c25b821083a7009c3e4884b12521ccc812851316421b9c4ac895f0eaa330c91089408393229c45184a910a905ee1e88553057616420b1c0271565030e061894e818f14b46c340c5872e125a061c0c302fe27941b180c5027e05fc31f923918b61d4c82686f3018e028c7da8ab91e8e04dc47f40c7827e2a3a062c0c313ca0d8c0bf80c502f6009c4148b710ff60b740bf8365014641343a9875f248a38fc3938fb507aa209c66f8806818b0d8c013882902fe27941e788110a5604fc40f904d09921d5489c91ad1dde3b143a1865b0cbe182c06380c502c60ffc26e41bb804e3c8a061c0c313c906661e985570a5213247998eef19ea374c32f80c10bad030e4ca852d155e030c40c89950a5e14b4357818d1422222c1fc8836831b1cb409c90ab1215060e33b8c8a82b3009c55840d7804e23f2061c0d713ca1aa401392390c7e030c37986f918be1e7c0ac852d154a2a645068e611d5e0e8c394865b0cbe182c34b86990c6a4c020acd23918b61d4c061863f0e6605647308a97152a220432c8663209a48843968a31151e29d41b686470a8e13442fc41598c7e03ae0138a9881af1f9440880a10d52205406b83cf01d60dd42ab80b116e21fbc3fd83a317960f5440f81390bfa06ec5ca40eb8a5a201c1ce87470161035e3f2882715b6204429580b10fde0e5c3a340b1804e20a2050c7330f5901061db81cd0e55009e020802702fe035c3588041004e028c0bf807b0d6e02846458553147202c40758c5114c23e543dc83cb0f8903ae58c89ed0ae102c63af87270ea6316c7b0893910ca1f1203dc3b102b1009e0138a108083009c03d8115005e000c491807b022a00bc0d6802713ca01041e185570d6202c423f8a1d119a14b41ce8759094a286451c866d0a960f7c50b920f0f9618cc7638ec50e360d34139815510b20e12058c11510c101ee0138003129e279402083c30aae1cb4358807b016243d40758fb7057648e4061863f06fa1bdc62d870b0e3a09fc0ef900b03063144485418390ca28ca0bdc13f103d02c635889e50082074c413407b8d62010401389e50fda43d4075863f119e31445074041804e1adc0208115005e280a020c0270d6e01040108a0680831adc3588027000601ec020893680f714b431b88748083279487886c4804f009c0588733008214bc59090250dde1e54122835d08fe2e04861837f055e1c3c0e4817b0a263c242f2823f03060a2443d8913134a01ec4d04183808202c40bd8513048a14bc5c083c3164206344ee818313c106361228041016214bc5c083c308fe24620bdc245008202c42978b8107864094373871f0bde11fc59080270ada1ac455f896723aa292203dc0b106ba0bdc3994027816209141ae818d1ada0554013852f0535009e01386b70162064c0c68dc51ada0f9439982eb0d6209d45528c8b162e3b7c0bd83bd00f642dc1c986230332151477b4275804e02c40c686b11ada0554122835d0aa609ec13a92ae84f713b430c4275a0961d5a0ccc90b0a2623fa0c6c24501620634297847f1642430c645859b0f8906360588245004e0634645872c831b3e0445640b191160104297872d0d6e02843588c8b0aa62abc05891ae828f1b9c7aa40b19a7202b633e8cf0808323e4013c041004e144c05692b1153d02b612280ad06ba009c02081ad031a152c0a380b1129a1f2a058c027048a02b41ae852d1f0202c43e7875f0e4e1c441f8418d804e02b42898245031a252c01380ad0a26091402081ad0a9a029c54d866d06ba14b41cb8557078a3bb46308c0b0e4a05542f2871b1d924c0c2b8418d8d260bac7c086ce815b0b6c0204027808206b4122827b004e1ac4958854b0821009e122827b06ba01040d6811505d602b49528d6d0c0e34fc00d8027005206345538d6d023e15a41f2901b1b8a31448c792a50a9a029c58b8ddd19361f6c24f8dab181a2b4a0c6c1ad1ada047c0aa856907ca406c628918f254a0454276818d033209d43708c9b0eae456c2518572815b091413d835d072e02b450089510aae0f148de427b8082045444680ad84f6010617980410ad209141cb85f70b8a1ccc1ae8513153e1c0c399852d0d6e15ac3e7860d0eaa1d7c51c8c5f0e4e19bc13a86970d320fc431685e50f9a134427080ac8b8b01042e2888a8e072a9466c846b05ed0bce64580410b8a09142fb888b016314b42a983970e660d743e780b10f961d543af837f0e1a317c39382f30d320fc40e485e5055e09a22fbc041254a2aba020c0410e59166e160891280831c0c122804118a22a9439985530bee166c09c88488b372c6429685710ebe1c9c1cb859a8e071aa455286b1155e1bae5e58a9e8a9719b42b28cd908d6391c65d4511896e372a098c38b0f0d02b6288854b015a04c491a46c58d6e200a2e2c3e50ad20bac39690290b8918a6628872c862f20245e5880485af1b9c18b4233a026294203bc99b19e2101c25189e50786) (ReplayFast.packedGroup 6 0x8443c8003044e0f1c2aa8d03055e42d207dc6bb01f609cc52d40fb8d76035e01088de815b008406b409380421aa44778093154a154c2b787550dce02b406380030126008447786a9154a154c2b787550dce02b40ab872d044e1d4c3cb8e5718be009c0a983d701860eb4162862f215e323c73e80fa82af1aa45528733004203d45e588390f5649f443e41538d522a9405680210cce0df41398bcb11c902b601080271f9e2f2c0d64093804223bc04980c7015903163ba81e707b61cb475283b9044e339c987826b0cf2099a056c02111de024c2aa856f0eaa1b9c0568733004200bc64582de815b024c35d80ac8187000c1b4872c815b008447785550ade1d54373866706fa09cc46f4093804223bc3998211005e154c2b7875f0e4e1aec06185ef0126008401388db04e6290a049c02700421ccc108802f018615ac37484c106da0d6c6104021815a024c0108a108183058c2898aa28127024c1f380270ad61b0405687331d7203040628093015a1ccc001815302b2155464a871d0f2e3a7432c894f02ae159c963834882af035434a4153815a024c1ae8aa50aa605641e387cb155e024c0ac80ad192a1c7c386870501820f9c010873306c607740a986df1335054e1f3836307761f4c0a980eb8bca0e0a060c0ad02b2155404980c11929031604980ad06ba0e5c776871d0aae056406284a50e66000c0bd8a38818b02b4049835d072e3bb42ab80c18e4a1c6c141409383320e8c05685130a5a03ac53081590aaa1ccc2b791d70eaa1d5c62f86e10d2e18b431a863105e60314552829b012625544979067079a24fc799804f0339024e2aa856f0ea61e5c62d819301263c348368eaf1e9203040ab85b30baa1332062c2f3015a03140ac42f3800602b43998a61033205642aa852d0ade1d5462f83a323ae1794979836b074614b434b862d015a00840ea8bc28333267c530417b8f2e316c786906d1d5e3d2405f81550c12196434a9313197503ae530858f103103168518a38815b02b444540b9804e02e40cc886e815b02b406280eb0c5205ea16bc3c726623a7c798417b85e60b5c0bd83c700061cb4814933105ee14ac4a2814512410bde001872d205200bc7988663026e247a179c2d700061cb48148c7312450b5e0bd80030e5a40a499886dd26650a5601389351f8a0666679927482f7000c396902902f624e2075c027018a000c396902912a5031631480ad018a00bc0758b71033214ac51840c5815a03140cc80eb07a614ac072813716320a541a98a0a852b43b439240c580061cb406280ad0efa0662075c1990a5603aa0ccc02f05ae2dc451c82f305ae1cb4072800303320a5463985e2852b0a5400183db005e154c3968227224639ac87b85710c12196405f87530552316c157906d0c6605548f98a1283330b5c179800307b600bc396822704e204e417b84a903322a3a17bc003224643dc6048609017e478a14ac0030e5a089c1ed83b719ce04dc19790bf1632448c87b8609017e32140f281e7052a0734987889f000e382c13642f3805e0b5c5b88a3905ae00bc1e9855300061cb406293390ae23cc43a9865918b641b40aa91f31406000c39682d707a6031499c8d11017e089c1ed802f0aa615c43a9909b03ca3cc462d906d09de145c23282f30272183a179c32f052a001c6ed42d785ae009c1798137143d0bce013839715320b0c90f42d78e5a000c01382d7018a299216bc02f0e5a000c97f82b5804e296451584a90c7505ee97f872c818b0b148ec40ad85b61ea4001872d25fe02b409b87ec815b031405680b1027205ea146c35b07d905ee41080c7872e0d6c33040c5815a00bc09c8316815b1aec56d81390e5a000c81487c30e5a000c925910f005e02c41b783970aa62c642b891270ea60abc15a87f680ef0d3c91f402f8e5a0454645400393ca01dc0ac80c701ca15540178003018a05ec9078a9f0d762abc2968571015a23e20c6c5dd0add05ee3aa86e7204a23e2062c02f00ee031c07280c50e6615343b183af036e1d3404d857d009a2b7203bc159018a00bc001817b11f200bc00181590aaa031c062818d241e2a7c07287330ade15cc2968a61155e32541dd83630e3e266c03b890907ba28e20c6c75f0e4e325453040c782b215540178003018e23e40c1c52f04e9031e06380c50e66329440c40c7818a05640178003018e23e40bdc3d10a5e2e0453040c7804e0314399856b10323ae436040c582b20a3407280c505ae05ec35d8aaf11f202b4063417b851a03943968c8b005e0314179800281eb20fc8438892818b0b5c17b888b02b2039401780030e5a322c53083970576031438f872518be1c6c93a9221209a060c296817b0e5e23d447680f511d1060e396802f00060314392871b02b249d41e882bb03062a1c8a9818c830703940c142f785ae222c396811519160bdc1b887b685ef00bc001815906fe045417b872c870b42ac3dd437f822a44fc2aa87b7028e0fda1beca5324fa23821b1c0270ad64b9a17bcc8b104e1ee413990ab103d051e0a3875485af0b5c445802f05362a94001813905e71bac4cf42d78c520a3444580e50d522a940ac802f000604e416b875f0e4e031453042d7a4ea1aaa168cca105a10a6e7a88770851b0b6c40c427f8a5a009c88a87bd04eb3b4481241ad804e06b434986a9154a154c2968a931046)) (q (ReplayFast.packedGroup 6 0x24e40585a10fad020e1b6802107b60edc7448cbf026a026400681e502e6334438c81a70d0a348c12c824c804304dc50882eb012600847318f530106031435a80b90f9a04e44e689ef06462702041c02101263d4c73184ed0162020c06380a10f9a04e45518323146902860638083012602840108f531cc61f3486c8a38818f024c0108f53018a04e453340c597960282061cc67038603061c38f888107024c01082eb0171008600189e301421a4c049802107ce1b040018fbd01120aec06090d902722ada010c00301421a4c04980c30d8204e40108a390106395c3cd8c5f153900861ba816f0041030e00186b714bd03060018a368143024c17580a10182398c7a986b90d6a02e44e289d113ee1f3419140c18006278c050c0a10126028c7318f530d721ad453182bb15660c8c51d40b99b7a3d4c2b183b71d1232fc09c8135013202e4006816d0606487499e8043034e1a3c1698f788173314425f40b19ada059c1f28dc50a86158c7be81390501028e0018aaa8143000c05087e70d721f8a050c0a10112024c73186b90d6a1ff43f883231055028604980891ea61ae44044093929e04e405083a30126206405183c505860fbc38f8c5f0e92277a056c6db12b1024e04986bf14c1024e09c80a11796024a050c0a113ce06640508397016202b42ac8fb712cd02b60cc8397014202b435a8ab28163028441340ad800620944b180a38ab63eda050c9e50d72000c0cc80a312c2000c2ac83970141028e001819901461ac44b240a380060e5c2ad80a19f6e205a049c003156d022600188168107000c556402f8006297a013c35115d9008630e851919460f640d3400382b2000c1e3808302fe00bc05c852f073600840508e570cc61e6c3d08f310dce1c9c88d80f707dd008600180b902b2020c0bf802f0042395c3d0872706aa452a010c08302fe028c08a80210ffe1fda001c083014605fc001919b14c1008604480210106028c05680271f6a259a013c08302fe024c2978027005e02c416b808302fe04543e240b1804e020c0bf802f022a028c001919b052a1f02010c027010605fc01781150146000c8cd8021015a22bc45287b100f63ed41e385eb039102b6041817f004e00bc5b880a19472024e041817f014601ec0014027804e02263498083014605fc001919b0375009e04180a301123ed4056808302fe045405180032336009c415809312d502260138969011202b2049d0f514e50226297808302fe00bc08a80a30006466c013807b01120ad44054089810605fc08a80888107020c5084089a1ea02c2041c0c30142030c04980890106008400182db018213d406291a91159031601088f68187020c0018027015a14bc81286e70eaa15bc2a8918f01f9024e04480830042030c12280930cba0914062824507a6155c08a8021000620c4077883f0ade33d477783a30ea638ac30480bf25c620cc10e8e5881271aec04940c58042451c46a409381060224061809301ae325438e802118b648f446a40c3848a02b2044c0890aaa060c05cc02111f1024e08a80fa8113020c0018027015a14bc1d090250dce0b943aa856f126647544a940838106028404185550112024c05c80f5018d030601088d48107020c04480930172008401380ad02c62c8455280e919863d1c3aa857314f609fa05cc0c1005e154c001872d044e008405c80c307ae0b141d680c70a5a15bc3a98797215e395c73e88a2818702e401785530042009c061852d0ade1d4c3af87970e4e395c1c880c50f65030e472836f11b102e601785530e5a0084001802711b6243c296856f0ea61d7c3cb87270bde4bfc1c84093818614bc0498083011202e4061852f02c62c8455284cf1dce3d1c87081d2818702e40568555018603d6296856f01ea03ec3ab86e1250903ee010883c81eb00843dc40c38112031a05cc0c30171031e01088fa818b0f1c1a940b98376022635d81590aaa060c0ac80830112031439686931916031c85580210e6609f405c40c780421e8c1c28732818b1cb401780c5018e3ce493e87530f2e395c1b18a30818f0314017872d00420d8c26382fb0ae503160178555004244fc2b787530eaa1e5c3738e571eaa1eca044c6bb02b20224050c52f0127155413a408982b2024c06280890042155406b83c7031a1d7c3938c9523da20b2044c09302b2020c1b187330112028493e888081130084399808902ae20ca062c021227e055c3da409381260306297802f028e3ce2049c0030e5a0da4396808306c6024c0ac802101820f1c26385730ebe1c9c1a940c18042237493a87550dce08ca049c1590aaa0084001913f0f6a0e5c1e3861706da33d468186590c120abc0624083812615540c180210106240404985550ade1d5462f80c10c5e23fc01089010aaa15bc3a987971cae00bc06340c18042020c48080930aaa15bc3aa86e71eaa008447f80830042240404980c10aaa15bc063c7570dc21d5437386cb01ea4a143dd40c180422404063872d0042000c060836911c10306396802100061b2c1b488e48127020c01380c0810705642aa8021012600bc64581830106008407d86bb206903ee04981590aaa15bc07d86bb0aaa15bc3ab86e1005e0084942883281f71d5437380210d76199a049c159012603ec1cb81530e59020e0ab8529010644fa0abc397004219841ae882e82a7) (ReplayFast.packedGroup 6 0x1de0108aa52636037c0108aa5026a473c2f385091d9233dc03b8fe1007a00845528c51097e0b4c6af87dd0111010611383b700422a941f18da31a4234bc3a586111e1e0a7c020927f214e17fc2a6867e812705d4021850880ef04d40948dda804f153c322800d084a012403b8c85004e18aa03bc54f044e19141db8c931992227c174829320fd009e31e869d1ec6162a010c13701461afc01380a300ee314435c8021076a1ad450187ed1426248c4bc8a151e022dc438e908f13f501de013808300ee024c8ff8605177d024e05180212532009c4918cbf013204d474486b5143e284c5b889fd07b6079428a8c590cb20abc75b40838d72028a03bca03004f028c35f81390146009c6288021076a1ae404186b500ee024c0698021076a1fdc16c834f1a6a1f0a03bca6504aa02c44148a3d03660d3c86080ac804f04e4051802700ee031c35c80830d6a028404980b901a60312049c0a30d6a020c35c80928143028453840c78042158c1f081a1038502865628255105228e416190c10ca101de013834d01461ae40418021253204e40508077017228e4190923f12a9031608a82488143028c09c8027069a1ae404186b5158a28e491f8aba804f028c35c8083004e028494b8139018e01dc06280d322d603a41a78323247e1922074cea30ff1031606280d394720c842cd8322818f028c0509297004e020c35a8a7103aa0b541cb80d301d102c641589ad058202c2050c0a30a860084013891d0d72020c35a813901260b5406383c70142017c02c80f701de182407a82a701820a9207ac1ef23f2161c2bf85c70dd9028601081a7026a04a405083c709da03bc0c88609038d031e05186b501061ae401081390126031c02f80f501ef158c8a140f5872e254c069c55b04ca28e2063c4ed0042028c04180270d721ad40d381350252034c83780c681a70644050cfab244d024e53280778126298a013c0a30d72020c35a802125323a2409c8077007600dc0138255014203bc30482a7055e034a077c5590d4e1e6c62f80b90e9228e41908954817328e41908966814309545fb82af014102c652690c112d5009e051813900424a6435c80830d6a29940138093a66e07a43c44077814604e40498cfd1d12008494c86b901061ad40d38047016201dc15780b901a70c8c51c40b984aa02e432890c1232228ba03bc255008e055467e81c70c1201dc2ac86a70f3a1c4c3a08a388163028c74481a7008a32fc058825915a5009e5148027127502c60518e89007e0084113808320ba071c1df8609016103163fe83210f8d01de05c8a3900ee2aea05cd191150502c605181390d721ad453285590d4e1e6c62f80ed1c0d024e05181351d1201640d3804717e6024a050cab30ca2430451e40939d12130c0d340838272028c35c836d1cc6150c01084ed0126314409a808305aa02846908fcd034e05cc90d874b01ea3a4a050c36d0d6a02e406980c5071638da041c0a3012604d462880830ab21ae41b6802107b6398c2a18cc1096a02c429085e1045a026c3c38e37017e0e2416a80a101de2fc40cf83450cb23a743cd8c5f01fa1d243248eb681df03bc07b80fb022b1e6c62f8749103d03ee40986f11c8103de2d087be81df16843ea40a185aa200c5f8819f068a196473089368127028c35c836d1cc61ad42a18021012612fc0508605123a075416a80d321be34ec7e68bf101af45ac57440d386da0f6c05c82a30552324c6488e4f0cae1a4419f81a7026a019a050c093097e020c2ac80a30d720db401083db09da0edc1138e8903ca05cc66881a70cb21a1472f8d23006e0abc15686090d461e6c3d08c5f0e4e02841cb904281434cdc8c28a4e8127020c2ac80a30d720db401083db1cc61ad42a184ed0126181448e80a11c6e04d40948389072a1c6481681d505aa035c05f874b0a0a03bc07d8bf1033e0d1432c80f71d3a1e6c3d08c5f0e4e034c3a4914f0c920bc468a40f794de24dc7a480f70f3503ee35c83db0aee1494312834502aa03ec4a783c7051903f62d089a881f7298c49b81bd0de603de62f89bd0e923a9c4c640ef86da40b4731874b05aa1c6435c860507b645ac40380ef0af6147c40d80f701f603f42e886910cb23a743cd8c5f0e921a6429b880e81fb0db41ed8f59083608c422e829f033e0d0207dc66b249903de344818481df15dc2928625068a38cc57440d787b601fc15182a90bbe47da050c0a30a8600841b68093123a1ae430280830ab20f6c73186b509da41bc69781d505aa41c42c486090142035c1e386a70f361e8462f872701a61d248a786491735034e4d48d6b01a5035e06b8a6f074624dc646853314cd035e537914f0e921e243cb8eaf1271028601083db05aa0a8c2ac8807078e1a9c3cd8c5f036a0cf419a8be309221d2440d40939d1232fc09a8099001a1c62041c13906da028c35a8543004213b404180a11c6e04d40948389071640b400880d708d61e1c07781d505aa3f3404981a717e203d62bb93090c4218947f184d881df0db425a85e105aa024c53280cf216103a62d0891681af028c05080830d721ad4063c60503aa0b5411e89aa8143028c041836d0042028416a80c502e6435405c40c582524b2a05cc3db03ca35fc81640b1826a04a438c40a18146398c04185430042247435c836d07b61ad40ea82d520e2324c64886571785))) (q (q (ReplayFast.packedGroup 6 0x95e200855f1d322a1c0f4c88707360fbc38f86e7035d07864438a7d12aa27ac47f831b2322286c1cd853919d62aec1f786b315f61c7c55c8a3f18be1a640f0847d170d031e16382af059606c40518e7f011a07a450888f9110e031a125ccd51c26003400281a706e60542124c4b9015239c411181131c4e3a3a0d8c13f02720b2c0d88232848b36c463341b183620684051855f099e470a0d8c0c50146069c0aa8139058e0b2c0d886b514c226bc35c894f156215745578d7311f106c60d88a60847314f405142378d6a07b6508893914e2289c5768a6c818b028c35c80a3020604240878055045a26c465c8109021e028c030805b00aa0b1c0d280c51d1e3c5c111880d116a07b412640c580c204240518103021e08b44d88957023e048c09582211d3608d411b8239018908de084810f01460b2c02d80610482105411b42398abe3934283423784822cbc5284233811a2982116c51d190508a667b8d5e844714fc83e8e9884431ad4051421f8452025403f846d0b5908761e08976842304dc445414f899e13540a741f780fe255a065d15d0196041c6de899900e507a676c8b39020e146c69941dda32a2bf20d8c139036204fc03941d795fa305421e8c1883a745742b1854324f204d46d8921883933ea47ab41c78ac62faa0dec0ff120d06ee8008dd503dd06d63428f148367350c19b8ea4835b15fc8314085999202120cec9ab0d362a620cccd27128d063645e8e5d11e106160ae815f125d060e7a980a282ff02341bb417b8052106a0b7c351055505b61ce8e8c82cf115c68e4159888205620b2c21503f6081c1098bad170e2ddc6ff8ad881e7158469b857a81b32b540728b83040a07dc5b990952126036407941638ab605746b94003800612b20b0c0030f010566001859282af000c4b84153800612ca0a3c003096104c60018a04806f00dc7c740b580ea03fc05a4031826e00c208ac55f198103f66e782a881f7158c6a48ee30e9d03a61b083590fe5034e1c38dec819f000c30286b91555023605180738d6a1ae406288f900e60e645608ac5143e033c4b483191ca6030489b8a4b13ea2a6416c82b3043e02342f68e28819f287c11a83c50be2033c25c82bd0396075c8608b7506da292a039c0c511f201cc55f8a1901a6256c18c8e53018229144f884851529034e29d8a19046a08dc52281cb06b60db40ea8b7480e701cc0698e53129d034e0398aaf01a603a4060894e81d303a448d89db063226244e140e9878e0e6411a82b3043e059412580e881a7249418c80c113fa2624506407381f609c40398a1d1196034a039c559078e14ec36c86d718b61e5c8368f0d1e923abc32f84ef0a2e01cc2eb40fb846a0b3c15e8b96818b031455240f5a1ce10a2077cfdf20d9031647c80c501821ae407789ab158a25a405483c50482033c2f28c7c81df266c35c80a90482179450883c706b631f455740c58d720312063c915153d031647c80c5018e2ac2074ce530632276c4318a30818f394c1cd89e50632218c51c40c5956223e406380c5129e232c07480d381a62922074c8cb01a6261411382c706b625b2069c36d06b62e92063c0d3128e2a5c06389da81a7034c4b38a1b13e5034e062894f0a7215641e3839b214a3d241ad914b18fa2b94630871d08ea47ba063c39b124e31ba062c925143a28344bd8b7113fa286c4da837b0dca31ba060c53f254502e629f8bd28163291c2278d96815b00845528ed902e23b5c8cc90bd070e0eac71b403180622982049c021154a3b640608ed68063008455280a30a8601040188ed902e23b5c8cc90bd070e38dc1d58f888063008455280a3016204e42af8cc11cda010435c818f0d6a00c42cd8923061e1c7c62f894b0e922542018c0a300422a942af80b1198239b402086b90062267405c897b0bde28e2018c0a30d6a0084552855f016233047368255026a010435c818f1ad61c7462d8797006203147a7906d1e1a3d2426a8155017e196428480ad198e002c049868f05aa075468c40c5947a285433d834f047100c66b5871d18b60b045098a3b15664b8c8368f0d0442088c01881608163010405186b9027202c448889510ea2250a058c18f078a02c44ce868101731a7c38f40b1878a0b04827871f18be2abc50887510e922a12056c54d2596004409881b681432d440508c3f088230ba050c445223d01de0018a768083009c35f8021154a009c97f908b06ea04a409a83b700ee0fd412b80410142328c28d8519015a05d494a8706815b34ac39c839304da140c3118e0f0d21028609480991ad2189c049404180422a9401392ff025204d47a88041265d01de001802725fe008455289b906ea04a435b813518a20edc8e4838f0142131403b8099039a179c86b80e101261c1c342803d230a2d144ea40a186ea04a409a932f0142026473b8dee814304d41db812923923aec1c7932880ef39ec6f7404181be473a013c021154a314409a80a100422a94013866d15221b02013c021154a01dc02080270d81024e2f380111d7614240d384251b1d009e0568f2f193e14247648129039a024c013404180422a9403b80ad2052089c09a83b70d6215941f18da3216e3fc42838fe10bce01048e740ad826a0edc33a81770a2a33dc04c81b680ef00845528077152219b409a8c510d8202862a18d5f1d12002c006932f097d) (ReplayFast.packedGroup 6 0x7a46ab818680430084552407980f20dd21f4cd0902a10afe141831685730ae415f897287cf028c35f83e5858629821efc2c3057e262a1bac48308dd051e1ba8731028d0c860de832087b32f3c908811882db0e740b68533151a0e7c4a543d597da044a1e8c5611d310ee61dc8c3c854b0a9405043cf9bd2370c78c8cac879b1ab476e43a787520e9c45c41eb95a607ac6ae43cb87b648121e4c509089e08a21dccb6f188d0ed61c7909901a50eb63438be687572f9c552439987322ef21d1cbab23022ed21d0c2c306790e665d7834f17550e5e54388f91422263c2988a668723157c1368e4d04510e162a4926e84cf099c11143838fd230aa1bfc3171031054e2188152828f10c40a3437d886210121bdc43108050dd6218841e86e3110c53c405180a229e21b7c4a714f10dae2208a7886d310f453c4363887629e21aac43914f10d4e21b8a78869f10d453c434b886629e21a4c44514f1088e25c822280e70f9c03940fb828603ea0e4c43f095d056670f81c88027004c0ac41d38252074a046c3e701190b4609c82d085cf16ec173403181ca00c21a1d13707910d06146864282cf16740b3433f800a4b0a19ecdf10bd10bc6159906a856f150c00d8c6883bb167473c41d794f2077467781d682af0af415b815681c7389c071814a85a70bc461042cf859e03141694337897601840d3814908c63734280432f8cd2134a191c59f1f3d03be0ce80ef0331013e0278a78864304fc67e431b9a6e357a18cc5c90092157c217431785860ae44e7430f856e27aa181c03920121dac0c44301885238d40d3907685f7148c27b84f906950bde244846f00fa0442179cafd032a2d82178cbc9161d0bae4a7815d1549038e007800d01c50ba6483811a814302842318a78843f007401e8bcf0abe0ba41d8806700d23a6409580110d72087a174cd8f0afe4242173c44d19d90b96022834285bf359c134405380a629e216dc14d1f810526230814914f10b5e88b8a7885970ff453c427f967a09fc5aa42c7899e13f2160d2eb06ee2b5a15dd0571f990a1e169929905a9061e1ac89f882630d841af8130804f39fc09b802680ef0a1c0c38d6f066201146ca8243029201dc15ac55f04da41e20c3c2870662061c83c82ab8abe028a0c3c331008a0a1c12f81a3024e061c15581a3066201140938187050e133c674857f04be36546b791a705ce194c6f0828908350aae8d4806a850f32cc1108d6f056a1184155833103be05541a68a7f145a0a1c54042b58662068c8c3825f03164204159ce5301450aae6b78331086236740a442a580c601ac01e845a854714e43a184c908e61c020dec4bb037907862ae8c60829343ec0a481e116190a7e37d842a853708f44cd422f854608bc15341bd84e601840de8118852b072c869428d8a82028a141c6bf01450a068bf8bdc84ff150c7588f8a84fb2d745ed819515cd09d65b48c1f032a2c32139c0610976046a135c5df0939078621c8b1283a32dec5658b1115e105262228300818b028c35a8149018a2a1a0a4c0c10291031616382cb14c207841b08149151203141658a61055e0fc438f8c5f0dce1c743cb86b91cfe09ac55281d1035e24320e8c2cb14c239fc1578e57155e14dc7f9862d147223e494981d1142109ae62f8a61155e14dc7f9862d1c0a2a7c74088f88293078473f82c705960abc35a8a61129e0d841f8871d18b63f1c552855f029212ec5f5826d1e9e09ac486414983c2253c1658a6106c20abc1f8871d18b63f1c552855f1d321ae40628a7900a609cc13a81090292203445a8e7484eb02843478ad684e7043c56e426b910e0e6c1f482578e3e1b9c6264149818a380c090cb2f150d02e625c80b8818b078473f80c50596095c0a4826b1d32354c6e68dd71c3a3494036812107620c4c1a6826d14c2253c8e190bb154909ae12b81e1058e0b2c15785610abe09cc1a6894f154a193c79a8c5b0e3a09aa139c2750abe052412b81e11cfe09cc01480c50316375c6ec8d5509d2044c1d882dd04b20c4a13ac55f04ae07847198273929e119c552426d8a3637ea135c3f114c1099e747824084cb0d84530422b8d1e0cc45f24149897212ec66b810d1cfe03140148cfd1c8a138c20b853d0b0215dc115826d076214940a4800f08dd095e062856304ae043408384b9097635240e08d4b19ae0e3c0d883dd0f0a1dfc29e800724aa133c2f984fc84af158c73f80c504ae354c2bd80291bae1dec63381c3020206c212bc5ab005634dc699424997fe301c2788b5e843330a48d08c1e83d321a46ab885e83c3031444541b1870e3fa20bdc5a302f5032e29d9020818f2e9492f8b5a818b028c06384bb045a39fc06282cb019645748e0851b252208cc1b9813b034e047c4cc8db11d2a26c2065c2cb14c2028c35c8e7f058e0abc44388f91f962aba063c2cb14c2028c73f81b1058e0abc06389eb11fe0f0c35c8fcb1571031e0f080a303d2398c12b839b058e03140d88249150e031c16583730196371410c89d7145a2a044318a7e83d3095c0d882c7018a028c1248a87055e07a212bc0c7058e03140d880a304922a1c73f88eb06e60862124c0c10491086623883fd19fa30745858201043208345fe8c2f1b762f820f0c0c7014639fc0d880c5058e0abc200855f1d322a1c67e81e104ae23ac46383fd06e626e4523888f1471)) (q (ReplayFast.packedGroup 6 0x24404b83cf06e6069c2618998812304fc0598283012102ce05184b9045a14fc084806100b612647478e7081230b3c05184b902260a24068899880ff10c4141893680e7028c037853f0972357c141807300c20cfc167807f014e04a42a48c7080ff01cc03080a3097214fc6af807f080e028c03980610a7e12e46af833f050602341e884310c82069c1a6836d03d901fe22e8edd08c6011c34781a680e701cc03f80a3097208b429f8283059e1a14144868f034e0244904838d0a29024605184b90a7e357c047808d05060f442188a2714220d440f6407f81460a0c03f407381460a0c039807f8206042402d8055059e099c0e78cb880e7028c29f84b91abe023c04683d108620a0c0a48cc71c6a48440d3834d059e03340f6406f8506028c4458073019e01bc03f80910976043c08382cf148e02340598101026a331c066413585ae1dfc125410181461ae420240cd9cbe36fc71a878281670014214802905ad0246051822d00fe01bc14180c506da1ae416783bd07b602440598103019a034465c843281670f6c089926f0366255a048c0a3018a04040848bed086605240d38cb91aa613fc18c8f9680ff01bc0518283018a38ec167807f02120db434286b91b6e069c1de833515a501fe141807f059e01bc1ed80a3045a0db43428cd11b6e3a940598113148e02440c085488167040c0fb4091818a028c35c860506da0f6c3428ea50226291c93d8549011a04f40ba407f80de028c14180c50976043c0838685059e0f6c35a836d1c9e069c6db82ad0d720ef419a406f814610c414180c5055e150c09c807f027617340b98c9f1c6e04a41c48387072a0e2c09a836d059e181481682710a92004435a8a47022601bc04884bb19ca148c23687770d0a02cc34482ad249a10148ff8199033a077c0f3858b06b60f142ae858d184e0fac38e87230f2e1bfc35386a50436175430f85b305de072c112871682e701fc52a413b80fe028c09c813b097602840a48a5515ee044c6c8813505f904ee0518543050633f405082d7021a041c6638e37059e0e241c3838b055a36ac6df800b0abe0bec67d407f8146040c084810f00b6015471b8129045a00441c5807e819f01cc44580cf00aa043c0848103014608b44cc836505ba01fc937838f033e40da067c88b00e60d9410881a7027e05540bb8173031a06446598765133204ec0628149019e16f4118834101760f34059419182aa031405184bb1c6a033c04180bb016506361b280a3034e05dc09f8283031a12ec67e8e3505ae1a141e582ce831b0d94141818d02920b3c1ed868519c506361b281a702e604ec0bb813f018a063476e81910835063606281b882eb1014059407380e6028c445818d034212ec0868107014638dc1c58395070e327c09c8cfd034a0d3414182cf0d6a1a3c062860508620abc0ba82d7147210140cc819d198e0f04156860907d6314c75741a19116028c039818d034a08442a1834d086203141578d5f0af615840ea86b90d1e18140a4831905f228e4202819923fe06741e08aed031e0fac16c89a5052a1c7a0c6c073111606ec0c680a30976357c2a0826d00c20314302826f046e1a3c2318de905f1063605186b9037601cc445868f014606841108373031906862af84cf0342470a0c6c1a5018a181421882af19fa05d4202818d23fe095448a85fa84df028c6af8527069a03141578405031a0b248da83f08497311461d8369162908de2af8cab20f246720ddc0731116028c1a6843105060dcc0bf8236837310a490883d4832315fc2178d9107a905d658a8c3106e23112059ccfd016504b65438e5b155d02ee21880c5055e10140cc818d05920f141f7871d0e3e316c373850f037102ce58a8c3106a630ea039c0a31116031403980b3097601845ef8337056a0642059c0bb0146157c14182cf0166358413682ed025a1a141258502825b33f405040b381461ae414182cf021e069c0ba812d03760a2c65580b3050a161c2bf920b0b7a1a441378656825b043c062812d03230c8c569412d821e404205dc0a30abe0a0c1678af7025212ec087810d020e069c71b8175026a0e1c1c58011070a148c236907905260ab2039c88b086203140398109034e02ec10881d524f201140848ad280e7222c0518283059e01cc081810f045a49bc4ab8129010604b20a6cde31c620b6c717412d80c20a0c16781030146043c116926f12ae01540628ac7025a02341cb8a6280e7222c041828301460b3c21880c5034e3a1c08f81910a92011c022811309761ad421b8439029a1ddc6fe843500e644a464b414d8d22053420b839888731a246e68398886f084409c8e37070e0e2c1568e4f1922324c7af86ec886b0314302840517a10bb6051822d02060424030805b24de179c1c8429385260bb47f88ea10c2910ce0d380a1023e272a218c2b3083f0a0c167440f8b02103c23744118506237a202c283018a100e4c786d1150d0b261cd82c88803387c901811a83f707ec10a8b46874715e41d18bbc87ff19d467b43fd844e0f6c639896e869f1204273432795fa0d4c609425d9832304c1a78c14849f0e1c6be40f9809a2b5412c825d049e0c9c5f2401381f2004a1fcc5b5028d0fde1ed822720610b7e16f849a87eb07fc5c243ed86b203c41bac75b18850d665a98b3709e22d32059ccc5016507a61ac8a22830f) (ReplayFast.packedGroup 6 0x8e0c180230146009c2a181d30125008e0518023076638dc0978141005e01bc03f89c91cfe36c41228303008a012c0408309179902065838f9115a5012e011802f028204bc6d8806f139209141818119097601fc023814503ad00be011812f023a0ecc71b888b02520224040804b039a02640178c67017e027c5c98ad5032a09fa04fc3e7103100be09481832436011401783e701d22e140fe8ad6805f04a4076802e809702240118141076638dc0c1804b172d020601181830d7236f4044812902820ecc71b888b0102012c0b6818081030c240a0812f028a0ecc71b8563039a4cf462a817b097e1a3c22f8037008e319a011c183004603941f28081172e02260c182868103060c01183e5111604c404083771726013456b82f1059d020644581830262008c072815f010202240268ad6811331ac76a901681030f7401180e502be222c040808903060f94072809f014a3b7c55283dd01320cac07c905f037e48cc5f340a59ab602dc166822b256d027e072818301560b52044c15f004603941ee808103060f940b1888a810331ac00c8de5037d008e0af80230286028a011c02302be060c04080ab1dc20602040c0890252008c0af888b03060e041bb802f20de030c69d8cdb1b2634fa017c08903064a6407481eb04b22e4a011c15f01ae00bc011808880971f3469d9226804702040c182090426085c02580ab00461954866404b842608241c08377052e424c5ba402f8566057c05280d70096027c01783811ab6060c0c3402f856600ba06bc15f01ae02941598143005f055c0174143814a356c04f82b303060e040a1818786ee07aa06bc88b0306022409480d7076e36b4160817586c2061a06bc0890252060c3e680c32426035a0afc183193e057c0518cbf0252030c06b8175014632fc0af8c9f0306060616a88c282eb028c65f815f0252222c0c1817387ca05b616a8163809a2b520afc0a3193e39fc30281d500de08f473f899a828731ac0858c2318cd035e1ef82af03aa050c34780d68287050c06bc60501ad050e1bb83310c0a45ac17c40c38a86158c061413b863e097207dcce109c603ea099c4810052139c88541299bee19c4633402f830600ba089c53f1b49043e25d80a2821b2f3c6c7857f063504266c7857f00de087c717410780de046a081c36f150d03ae56e8bab06a62eba068c07d00ea127a066cc2d161e0d4c61b40c5864e3052039c5790a4901be039806f154902ce2bf840f001610aa037c28314c2020c11080a30abe01bc21880c5055e02cc9458e99021a1da455780cd12d206741e280ea819b0f1c09680ea8167031416484310442028c2af82af11f202cc26786b9019a440c38e871f1e9e3d1c56240cd92d2259c05dcb1f222102ce47c80c5059210c411080a3055e1ae4059894b12d231ec4b340b384ae440a03fc5430ee501ce03f80a300e604243b480b280e7028c05d84bb00fe020c066806f00e605742768193086203440818b331bb2044a081c0c50c0a2c745b5917916d90346037843101a22d6c0c98101808e3502068c0a3097601bc0c98431018a11740a4859d004a106c0a2813316b62fb40c440bb80fe01bc039815d09da064c21880d101760524067818b1e3a0b7408091550d121a146a0912905c9040606684ed00de01cc0ae80d1017605242188193019e2ccc6a880c50106181409040bb80de01cc0ae807f019a03140418605014604343b480bb177d034671a8b5a819f2da45b58363159d033603f926b016701cc03780c5055e02cc7e382c9019d02ce110808300de01cc1418a6311be058c1e98a6481231a145f3407f85060b3c157806f00e60314141808301660344276807f019a04045df822100de064c0628605035a02443c680a70a22332408183870716050c6d082ac8203028c2f28405014e0902048c0a3018a18140d684b9014e144404840d19f8e0e74067cc5b0e3a440a066c0cd0506280a066c0c5055e0a0c0378073010602cc5e580ce80ff0abc062828300de01cc04180b3074e01fc11082af018a0a0c0378073010602cc0ae855b019a01bc0ae855b07a635cc20840cd819a264c473835f039614ec7598d72819f0a0c52d40cd8506088450440b394c6063c03fc603073d01ce0598073086222a434980cd00de10c406282af00fe033c0cc80d1078e03ae50889c7150d0346218822112a5033e05184310d6a25a405180a7018a1a4c03f818f00de0abc1e3899b14220d741f5871f04821c1438680ea819b10c41418939010601cc06680cf05ba03440808431115104060418431018a028c935814507661da40cc894b021a0424264853321921e3c3a284df09ba18b41fd831322aa0282068c43112a1033e066808309da01bc0c98431018a062c06788af126249ac1ab815f033218145b240cf886201bc04180c501460abc067926b028a06644a585330d6a095474540cf873a228c2d486b511610336276806f08620abc1a6836701660e7406681450442228c2d488b0819b020c0378431018a028c15788ad24d61ad40cc825502d902ce218808312cd01ce041807f00de0314141899108620abc1b0807312963e1c5eb407380de0d840628283132210c4157822107e21c7c37381af18de06ac4a4896b010201cc1e3827a81233bfc213814880e70314288406f9116028c03784b9018a08b4039813f0166)))) (q (q (q (ReplayFast.packedGroup 6 0x7948b98bbe842f05bc5d541b5855607d405881cf042e06d45de421783ea02c40b782ab029e085c6c48212842f073c15585030d0a0e620fac16f007200f402c817782b20e62058c01b033e0aac038806708b2113c0d280b102ee2e82058c2ab00e202c403341779712080c61c40b1816204920b7c2ab00e205bc0c1876f1bd505be00f816f0b5606740e9416f855601c492c8b7902de0aac0389259034a2e820b7c167055601c492c820f1761028e6f48e1d013a028a0acc6850a110546003800b00cd04e60648c80825b0aac09641358736440a096c239058d04860cb8183012e073c09680a1034a067c1ff8121032e060c04b812d0142067c1ff82ab051a032440690011e2e0694038881907ce135a096c197051a0324302868503be067c096825b04c6046c07a412d8d0a077c0bb819f0d1e073c10b8ad28243085c12640f597e2206204bc0290ef5023e0e580750231023603782d480c301bc4ba405b81ea054415581230a0d012e041805501560524037805b02b2050c025813d0269012e037815919ae17941348db9012a012a02dc0550c0a04b4125405580aa018403882ab08520234047805b073204e467e405b80aa0234030808f02de01c4155842900b635440f1408d843e086c0d2812100aa018403882ab085201bc046839903ea025c4cc421b8242018402d80550436370438a910a843f0a0c530421b82de01540308071055610a40f1cbab175e0d2c5da4121824201c41558283027e08ca090c06f02de01540308071055610a402d81e30802020c090839882df050c03841139422238c533816f144d028e08980a2821b0434051407380e6028a10bc2370145084e1d180a284234534051420d8792028a0fec3cf014507de8ce80a283eb0c8405141f38632028a08ac115014507b615b80a283d70e4405141e7995a028a0f2cdc30145078e13380a283c32bdc05141bd837a028a0efc2290145076e94580a283af088c05141d38636028a0e7c26d014503ce07980a2839b08b405141c7838e028a0e5c273014506fe74c80a28183030405140f781ee028a05cc0b9014506ee33280a28373354c05141b79d06028a0d9ccc10145023e04780a2835f39c405141ab9b6a028a0d0d2270145067663c80a2832f357c05141959c72028a0c8ce630145063e73f80a2831b319c05141879b7a028a0c1cd610145060669b80a282f734cc0514175995e028a0b6c561014505962b180a282c71af4051415f8972028a0abc4b50145053e2bd80a2828b15e405141438aee028a084c5430145032629f80a280e306945d280a302123a640d2806100b601bc5d780711aa62ed4200834b175501c60379207021601c46e0918280e3028c5948b4100e22ebc019806f172e03941cc81650eee2f0413c80c90daa1db46c68bbf027704a477f4121916a0482084cd8901463a64030805b00de04246a9857b08020e8a084c0a300de481c66381091a3104c6609837115f904a6041880c823b176c17b41038146170c29f8ef504d6162a07dc77701450216051853f0b6e0212076d19f0145005e0768049002e03ec6bc80a3253239fc0178d41154a32cc5f340fb81464a640248e7f005e03b46a08d85014639fc01780e881f3073401640ed814639fc017888b014639fc0178283002e07941bb803b008a031a024c0a3002e39fc01780ed000a0124022814f233903b605188b3002e003426a811f01da07bc33a80a30abe141a076c0a30abe171c2e4850c81d3031c4454037806e34ba00bc0a31cfe00bc141801706ee222c0ba8ba481bb00f46e340d587da2062055c45f05ad005e05180ab014639fc01780d51a7e005c06e9093014639fc6fb924081bb028c73f83db005e0edc113854301ba1a4427484e5054a15dc62881b71d62149470d82ac81bb0f6c19c839281ab005c1a3868521f900b665f80a2802f028c35a83db1cfe00bc1db82270a8603541fe839319a6351c26d8329253e2a940db8d4f005a1a2c347801706f100b611382590e12076a00bc02d062a09c403583f7007a09645f183b9177a0e0c1248597002e16c40f186fd06f9035e34584ea81ab028c73f802f076e0ff411383b71a8e0f6c1c98329014639fc01780a3253e2a947428be700ca4902055c0ab197d034698a80a2819f1704061c42b00de00f417040ad81862dcc0568af8818707cc1098ae0816f1a3c57780c515e6084c0fe835317e902b60fa820d15d502961ce81e0813701bc5cb409980de16ec3d240939d0a49b405040898542045a012c06f003e0092040c007000a32ea03fcba5032a2d6a03ec1031031014e67e84170097103c2734025804a046a020c05315a22b7c1058ad4805f04dc020402784ea033c169836324be2c1200ac535099215640ae83d317f2451430985d90de61bd432d86e70e861b84366916d09ba065c27982a30b2a00541a9837b0d8e18e2011c0a30046009c056802318a2060c013854d005e1d3471b809b23ca1f3416681290ac636f467c84b5091a3534965804b18ce011c062404b808603aa017c563070e070c1d983bb1a96008c0138c510a9a060c08f80fb1b7a12d4044802f0c0e035403e80d10f9a33640d68eff027500be011802707660e1c2b181c3023e03ec80d8d4b01ba36f425a838b0252158c80d829f01d5009e03784b9014e1e3416892ad02360e1c303801b0e9d) (ReplayFast.packedGroup 6 0x4ce0e681e480e701cc037868f0379028e0058109014e065c051413196462e9c5d181c9173d04b6183806c8257009476e4127805202840d380470859026604c8bae81e3142c0a740a385fa3642024c083150e0124051888a80930a0c5438aaf009223e41d4881909261b9462d80f1129e128c5308fc7154a0aac0e78f4f023b0884558404981e22a1c251810910322abc4a7828314c204745528751133606dc557839d156237c483489e5147205f4024411d81e2253c1418a61155e04367e38c5b0e3a26da078c4a3030e20641418a61150e23e47f386e70e3e03c4658888a81e32a1c051c28314c2128c03e8819155e23e47f386e518b6028c51c8191129e0884558833d01e23c32051c819094601f447c8fe70dce1c7c557839d043901f60f08020806f13b4251803700b201f40cf810d17cd01f602c845b0d0a067c5f34059836606940e68451089607cc0ba81e51e32093201bc4a3019205ec0d9805f034a01642768083039a01f4228844b03e610bc265817503ca15fc2c28347006e18040b4873680fb067c0d2805909da128c1418be7174a1a142658bbd0812101c03e8be70ce619ac2c5868504420b744cc811d01c234b41ed80a31b520a0208ecbe70d0a07347b581fd05aa0a02086c45708aa04345de8687174a03240bd80590442007c1078b7d1d0a053417f830d1be604ac69587370726037c148881907ce123a086c68708ae2ef45d2810d027e01f6742807c821b2e9470e807d841e2df2033c01f00fa03240bd81970506020c086888b023a068c0138021019206dc033411d804e03240cb8021154a020c141817b036e2f9c34380679562253c53088f90736009c552855910323edc4f28b7114722abc912865919a2019a03ec02700fa2ed2088c185148a056c4ad410f8b6e3322085c3dd025a070a00ac90b158a2ae400a8966820b016c56f40cf88d211ac2c584250021030e155801b0ede019a025c13303b901060358027804e01045e780730096007c02a806f0186305461c8da103fe2ffa061c073001602665de8355176901e61ed822e80e7009c0258dc10182010471980618f32014e34283aa8083009c02582ab008206fc90140418016060a013c00b00de0464025800b020e014c020814900de1a3c174888b2436009a029c2390192387a025c00b03c6002c04c839904260106005806f029e0aac1ec400b80c2002c0af810f0082007c20b822119210106039800b00a6043c0af806f00c2012c4458cd700810186030810500e7002c08780fa80c3002c029c079021e033a007c9cf057a25ca005c07302be043c66b807900de014c005899b001e08f2005c00b0012057c0878cd7001e0182029c06f02be043c0398cd700f21dfc134829a8017043c0af80050016050c029404b82be043c025407380e6030c0858104818701e408780c280e701cc0878cc702be15fc0858e79020b043c1cc407380de04c40398105168901ce0af810b0afe043c0398e79015501ce0af858500f201bc0888f37021604c42bf8a87021e0bd40398413023a049c54f413182be042c087813b020a04c466b8be4827701bc15389e48217042c2de806f0276041415380e88277042c0af857f021e39e408785bb01d5042e08785d300de01e4325859f021e057c09d807900de0a6a074cb4513c901e609e80790216043c075868f1c26069c074413d80f2042c098c10f01ed01e6087815f00f2042c02d8e17177901e66dc858100f2387c94e80738556133c039412d87ba05e496a412785962ff413b8c3282472ccc68b411d82623062007c00f010620346c78083001e329c0b3400f81062034722800f014200a434284271c26077a007c00f097d03de56e8bbd06e22eaa02dcadd06d22eba007c0831c8603dc0378143024e04740398123001e04b426c814500b6138c09e412d81ee049c041814500b604b47d4813d916a02aa093c0f70106051402d8ef10279003e0a1800f024e3afc0394123810603dc0a2805b02463bc40b3c8b50731048e04180f7028a016c0a1806f1c860474039812302ce13640b784e30b3202aa0b7ce7901d5059e04180f7028a016c09685091f521a14055405b80de18140c7880d1b1e109c215811d025a001402384f720ee069c1b9805a81ef020c037880d0f4a03da0a8c387076903de07b813d82760e6207bc0250efd033634280ec8167024c94e84cf055608e429280b31cf1024e6778413240610542bf8f25029100a6066815116160d2c586400780de0a0c16a82cf0b72024c25f802901ee2a940d58139000e03aa07bc68f0b7a16e45f38b8d174a08040cf8adc8053024c0a18283059e0f8407b81c3027a00a40cf80ea81271a3c2dc81cf01da2a942de8be703c600a409f819f01262b4a014c0292215001e1138e170b7a16dc11d910b1c32001c00281b11f5d0546066836306d630aa09cc0b1083a0aac0d980710036084409c81aa80e3067c058841d02ee0694141920301920aac0cb848120a6007c30d841902ce01c40a8801121ae00ec1108c9102de439c01782d5063905be70c91291f5a0ab4167876682a30aac038815082730aac2f384fb027102c61558071034a05bc0fa80b1036a085c101806723020074610820f16f5080e0e6812103ca06941018ba322e62ea2101c5cd08b61084155814f0436067c1018b8b07fe400210dc1cd0242)) (q (ReplayFast.packedGroup 6 0x16401d82a70ba203ea02cc019037e018a015cf6f0109001e0028059000e055c015845b00e22c22015c00702ae001404e80590b5637a4003802b02ae173c05c402b800e06ec033800702ae001402c85ab00aa052401580e100f9019e02c8de904a616ac6f380671d0a001c0ab8043000a01ec048905b2062417415481491ede027c047409180b216ac6f3800702ae0014048809d80aa0522048c3e300b23a146f4807b0056001c0ab8043000a115c04f808f1bea0dcc2d3408f82b22a940cd832c80cf001c20380591bd200ac2d580c902ae05ec02180051a42037c11380550292019c150807d8b9e0032033c04300fa0fa2030c5cf0be9001e02c8043000a018418286c30156167c6dd85d3016e001c055406180b21b0c02c800500c2019c02a80ab0b3e36ec2e98007054d019e00280fb00aa02aa030c04305060b3c1bf80550189016602a8059000a0184014859d0d0a023c20580d10376173c5849241012202bc051810f0206027403380c2813b010c03e8f5d013a1454873824280cf010c1418066818701640478b09248202445cb40af80860a0c0f8837f1f6202b61968aa48147024400280290b3a373c7088495008603d2048c283059e02341478f6a811f01640028061005216742e985bd1659018602c800502ae03ac34781570b3a174c2de8007015901660028055008605240ab881900a20412002c00500b2023c04880a300c202bc2e48be481630e7432640af8162010c141800501461024030808f012201640ab80c90b1602e423480af093a048465940b1800a028c204840700c2023c048805902ae02c405c80c30366041c0f980ae818706540d982ab20ee10ba058c005011e024405180610b9201645f240a3800a023c0ab81cd02e90246224824702e9023e002809100b2023c14180a2815f02340338ae2814702340d981f31a3102461418005011e0164046809103e606ca048cd8900d1023e002808f012216ec2fa80a28123023c0548059000a055c20e8091007a405c0d280b119661d9c130850b03650246047800502ae0282047c06100b2001422480c9015e0274243808f19662f92047c2ab08461b2202cc0590122455c002808f00c23bac10240b98192162c2fa915881230164002808f00c23bac0ab81af1e36081202cc005011e01648b880908147055c0994091800a055c03880c90b1616940784071819201c2047c157019216ec224859f0b1601c623485751e32079a02cc00502ae0164037808f015201c45c7844b03ad023e0e681fc80e30164021806f000a055c05482df0bea172457f81cd00e101660028157011e00f4225805921b5023e002815701423bac204840b15fe379c78981ae80e3055c0fe803d089602e486d400d8b163dac0ec4005804e01c4006800521f203da045c0b100d501c60068cc700e22f3c5f24071804e00340028071011604ec050408b801a022a038c06b018601c2045ccc71a3100360028cc7228236242dd85d30b3e003409e80698d1e02b2006c0051c1e04ca002cd7b004e01846638be5000a06740a1834e800b001400680690b5601ce6f381ae80d301846638be480bf03240cb400d80c2331c78d8be4800b018466380050916017a002c061198e001402f8061198e2bfc70a800d088e12040308cc7019209a4034808b054e0aac66c8525083213e48c690de80d32b8c15c8818801b331c030857f0b56358c57182a705060dfa002c0050b0217041108614800b36ac002800d1b7e0aac20c80cf19b1019e1ef881880bf300c02f8c1880c300f492c844b003e010c034402988ba00a202fcafd0692305a02cc0a100ab067c0174043850601bc0058055004e072c0b48119011e01cc05081491836010c008805901460dcc1b6868700be05fc0b581de80bf002c02a8073014205a41b98e85004e01bc08c814900860db412180830396306c02c80a30506298c5718af502250166013806f001601cc02a808f023205240218cb8806f0aac0e791c2805f019c02f8055005e377c342820d075500be033802f027201545528157006e2ed2017c0590cb2069402a828300c2008409b802f0cea075416a81250ecd0186110808300aa018440c8a87012240ac37286e70f2e1c7c06980b5858602d2069c28312723d2453840b5873604d4821896881230a0c471890b121a0e84456405980aa019c10681a50d2238845528be700b2113c659804901cd0166227805880cf019c20e80b1179d019e02a8067097e04e4552809100aa019c25f8139154a2f9c02a8067097e04e40a2814307321204292834f1999019e0c980b50d0a019c1cc40b583d60eaa030c05500c205940d9818d231a0aea030c18d02ca070c1c38061021200bc7c44061810605948c681910506069406982cf1ee6206418b814d031a02d46b68165231a070c0c8806081a7006c7e6818c80c30184069414d841a1a1426b40d39ee60a0c16781a502a20b6c0a6838701a63924721880d1c4244620a6c14d0ecd05467b98283059e06940a8831c82ef01240b7c0c9029d016e02d8bbc82d301bc0de802680072d8c6108c25183e00d40014131801601bc072819317262e9c03681310676388c1fa4167920a29b497b8e8082bf002c25f40b3814202cc0a4413f8b0e4a6c197413b827604f609e868f01d6331c1738ad2827b04e43bc413b873203dc20e80b10ef1) (ReplayFast.packedGroup 6 0x45a006c027001a0054005805d00860aac0ed818301790036013800b039e07dc21181830022065c67b8683051a045430282270252010c44582ab03b601bc04b806d18e60c941d8814b19a61a1c342912903de3c640988a8709ae085400640118016026c008801915ba2efc0098bab004a01bc08d811900ea000c021820916fa16ac0e98029007e3c7c0c5818907b601f2014c09b0022006456e8bbf00262eac2d58043111639a403f4019804e002c0e7800300860a0c041888b0032114434280ed003f253c5308aaf021a2a9200cc0110086009c445808300160884141801f01ca0064225802b032e00a45d88b43006629845588aaf154a0fe41b080b08053026c00f80270032002c02b802908e201bc08b820b16fa37a47428e1d012a1032015c02700ae006401484710086002c110806f003e045c02e81090472060470e857f192200ac19d8e231eba03a2015c239021201b200cc0110052009c005845b0056065c00c8bc708ee2eb2015c0431116020c1108283003e000c0378cb301ba0a9c5a289cf13e60bac4a789f506c2029200cc00b004e116c008802908e2010c037801f022e015c04d8109047200640ff8b9100da0cec2e48e22803308e408484710086222c041828308ee00640ff8b870b9232ac711836708060d845cf4029804e01bc005801f022e026c0e68a8703ca02a40fe845713362df411f820b178d007e00580ff035e2a1c041800b0442009c14180ff01362cbc22584570022007c01485af0006009c0728147129e29845588aaf006a08540524029976611ec592401f801606bc5958bb722f22f1a00cc04300d9000e00c82210006010c445802705060acc1a181c714c223e451c8ffd153d000e013800b2566000c76f805d025500660058186802b002c03781192436046a008c00b1769003e1cd800e801b2edc5d68479165500260d2806a800f002400c81ec800b064c0204001800e0004002800d02ae0524014859d0506173c008801501721a3c569915507ce2e5a00ac149005202346f4806880230014141800d0002055c0a48029000e1a3c584801500223dac070828f0eba1f72008c08d07be37a48894007801a000400281570052102c0a48819161211a401580110d1e001a008c0c90556056482981f1008a0a24008400780560004002800d02ae00a40a4859d1032173c00f8de9000e222c060806f007205243428cbd04322a9201cccbd05e6081c13e402b800200140068157005205242ce88190b9e007c6f4806f00d1007e05480b8802b06ec006c027103201440008adc800705940854001803e00ec04d8007005600ec002803900062a940008cdd001a40145f3400d80de114a000c0030056001c020800500ce00e422d888b00762a9403780e50812469c000818b0506005468c81bb1bd203847b5800d1e22172a00ac25f04ca2d2c6128c1f02c23082000c45b0812000400a9005177a082c10a8b7d1cd2086200ac1bb01c230144f2400f875229ba000c0e508b610242038471169e0d640a990050e7a07ec36981bb050600044cd82b1001d0006070835901ca11c411a80a9031e020c7b58b1b002a3c4400083a914c204448b1830e8077001c0018d9f1032231420f82bf169100e60158e33000a014c015c2ab000e0162001c003003f001c03380c902f5000e001806f000e036c003800300de01ac033801f007600ac01c849b00c2023201cc06f01923664078402b800e00ec001806f00d6019c16283d7039a05d40f2801920aa16641288de1075e32147c981630359007e0028003003e001c037806700d6116c8d38de10812093478b8072803f001c03380c902f6001c00f806700bd007e003800300de420425e8aa5000a0eb2001c039004e00e4003828900e2007c002802b00ce10247048079022a01ec0018089022e021468c80770755022601c8071000e019c03d834d022a000c0028079003e1024079840705660a0c63580a7054e01dc5f38167153501ee0018071000e019c0e6807900720a247048409003e0014015807b092a045c1408085801a01f414e85ca80f7019c064849d015237a41404003800e00ac2298079000e019c03884090506001401584711be633142e38da70b163dac03d8b731732083c001407b93360af45304079800e019c01c82891c1201c42048005005603247b7808500f202241ed82e300fa01ec2df858b19923e4c234849d18d6093c5be8da722f901ee0388039051238241ed807d0812001c0338057080e00ac68c810316fa029c03d833122f90226038803905123824003806700ae41640158d191bd201f40548088810b0aac26a8ee525b203b203cc039051238240388007056600ac03c818b07b601f45b98085066245fa042c07100720a247048007056601e40c583db00fa00ac68c407d9d0a3f0c6f44079800a01e4056407ba0b20a64171812d068901e603884091ede001c03380390512382401580c90b7e3d7c2c58cc907b60b8c234849d1ae231ac054824f1bd2369c199403980e2007c002800700ce01ac6f080630942102415380391ede017c552807b00f20cb203dc2a7154a035403cc0791ebd01c600280070056019c22d8007008100ae033803b0055019e005815700d500ee22b8040805700ec0158067054e47e42de83db01f9019e63581e70a4201660d9804080771664285849b18d6))) (q (q (ReplayFast.packedGroup 5 0x7e000888b02be00540dc8093024d007604180bb155d003e0018001094605da005c8f9023a003c4a78083050600740aa800b14c22abc1a680ca803b020c0d4906c801f047447c894f050629840418aaf001a020c141800f0aba3edc445906907a614ec77c80871422279451c8c7313350066000801880370004006801b077e0f0c1d281c507e627da00dc00d1fde243200bcc73002d00669088e35038100560b8800a800f02040034013850600c2000c28300062064530808300060aac000802102ca05b447c8aaf1e8e1c7c05a400b805e069a000c2ab02ca004c08080130002005400c801b02860024790800a80370aac28c851f22f6035a00cc003002a004c1558019179e45ec227801b05490066009888b0556059408080c6802b0004009888b0556146428f85bb1b124504224842f09d6011c34680c68003004c000801b0039000600c80150002004c155801f060241dc2178cb50b9e1a4200fc019002a000400981f30556002483b8309085e173c5f24001828605941558013025e39bc4458141003a031c28f86870d1e3e8c000401d8006372200ac0030032004c0f9888b0556059400a812f061639bc0638bcf1b1245ec227803d09963e641a3804902222d6200ac0190026222c1558165002a007418580c6803b07cc6c4868b174a0c440fc40198032004c1559319085e161c2bf80830cad006600982ab02ca4c646a0842f196a10a42c385cf0d22050c000c0010015004e0a180030032004c1558aa5003a2f9c5da86870d0a012422d91a70812000c0a48bb50092018c6f0907718a20764126401d80260aac5528be70d0a026200cc01305562a940a180030a3e2f9c5da86830d0a01248328098802b2ccc05e401385560594009801500320aac0b28b3302861fd40a482ab02ca062c28f86850d124934000401980060aac0b28b33024603ac885805a802b050c0018165055600540918add176a0d8c5d7401582ca0aac719800301a201240a18bb48027000c84084bc8017000c024800b006e004c00c8065002a2a9200cc0030016002422d82a503e6007459d40158d0e0dd2009c003009202840a481f31c2a0742005c36d034a0dcc050814919563a145f240098012002c347805a8013000c0044011862e00360018818801700343478011084e002c2c3800080232f3c006c00d00060aac09f8001097d0036155816f00061a3c20e808b0165002e00184bf0165000e14180830016000c021801f1115002e00582ab03b6060c001804300de003400880e302310046013800b039e004422880cc8023009c0068011022a04a439d800b0306000c15581db008601bc68c8f1901c6) (ReplayFast.packedGroup 3 0x2cd2008c001001a0424110814f004600240af80131116001c00580170506113c063836700220b3c67580d880170a0c005844f001d002e04186051b062a945f38659177e03bc0ae8198800f000c00680130016001c6fc400b801a004c44582830016003e00181730019002e006802d023e03e402283e7172e09649204009801a000400981b311160034027801300822b72002c28314c223e4006801d00160a0c1f28001001a00140d9800f0106088400481a1017e3fac543400980362a1a002c009000a222c02a8001002a006400f805b01d60324025814e800b0034027800515b90076006828307ca23e4141801d14c1)) (q (ReplayFast.packedGroup 2 0x134566400b800a001c0058687181e0eaa005c00d000a000c009888b00460a0c0058937125a0d5c5d2400b801a0014009888b000e000c141801116ae002c0f44011801a000c009888b02b628e2005c36116ad000e0008003001a001c0098009111604240a7815f00460884005801701be00446c182eb118a) (q (ReplayFast.packedGroup 1 0x424009814f0012057c44580070016113c0638001001a004c004888b000e04240a7815f089e000c01182830022108c8e184d501f2003a008c00d0222) (ReplayFast.packedGroup 0 0x68001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27752 : (runProg 6 (evenMask 217) (s27752,get4 s27752 0) p27752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h74 h80 h84 h103 h108 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u17 := (R (R (R (R Z4633 u39 39) u56 56) u103 103) u120 120)
  have u81 := (R (R (R (R Z4634 u39 39) u56 56) u103 103) u120 120)
  have u33 := (R (R (R (R Z4635 u39 39) u56 56) u103 103) u120 120)
  have u97 := (R (R (R (R Z4636 u39 39) u56 56) u103 103) u120 120)
  have u20 := (R (R (R (R (R Z5393 u39 39) u56 56) u84 84) u103 103) u120 120)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have good : Claims4 f s27752 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4849,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z997 20),Z5599,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1730,Z7606,Z1730,Z1730⟩,(R Z2782 u120 120)⟩,⟨⟨Z247,(R (R Z5025 u56 56) u120 120),Z247,Z247⟩,⟨Z1170,(R (R Z5785 u56 56) u120 120),Z1170,Z1170⟩,Z1951,Z3051⟩,⟨⟨Z382,Z5176,Z382,Z382⟩,⟨Z1342,Z6824,Z1342,Z1342⟩,Z2235,Z3521⟩,⟨⟨Z556,(R (R Z5446 u39 39) u103 103),Z556,Z556⟩,⟨(R u29 Z1474 29),(R (R Z7406 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2507 113),Z3855⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4887,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u29 Z1050 29),Z5652,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1799,(R (R Z7705 u44 44) u108 108),Z1799,Z1799⟩,(R u113 Z2927 113)⟩,⟨⟨Z285,Z5058,Z285,Z285⟩,⟨Z1194,(R (R Z5821 u39 39) u103 103),Z1194,Z1194⟩,Z1976,(R Z3209 u125 125)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5238,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1383,(R (R Z6934 u16 16) u80 80),Z1383,Z1383⟩,(R u109 Z2319 109),Z3616⟩,⟨⟨(R u74 Z594 74),(R (R Z5490 u56 56) u120 120),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u29 Z1506 29),(R (R Z7435 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2553 113),Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4920,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1111,Z5691,Z1111,Z1111⟩,⟨Z1831,(R (R Z7798 u44 44) u108 108),Z1831,Z1831⟩,(R u124 Z2976 124)⟩,⟨⟨Z302,Z5101,Z302,Z302⟩,⟨Z1215,(R (R Z5859 u56 56) u120 120),Z1215,Z1215⟩,(R (R Z2080 u103 103) u120 120),(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R u74 Z502 74),Z5276,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1407,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1407,Z1407⟩,(R u109 Z2358 109),Z3703⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5525,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2613 113),Z4773⟩⟩,⟨⟨⟨Z185,(R (R Z4983 u39 39) u103 103),Z185,Z185⟩,⟨Z1137,(R (R (R (R Z5728 u39 39) u56 56) u103 103) u120 120),Z1137,Z1137⟩,(R Z1869 u108 108),Z3017⟩,⟨⟨(R Z351 u103 103),Z5141,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1287 93),Z6793,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2161 u10 10),Z3434⟩,⟨⟨Z524,(R (R Z5303 u56 56) u120 120),Z524,Z524⟩,⟨(R u20 Z1430 20),(R (R Z7336 u44 44) u108 108),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u109 Z2411 109),Z3765⟩,⟨⟨(R u20 Z941 20),(R (R Z5560 u39 39) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1593 93),(R (R Z7524 u44 44) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2720 113),(R (R Z4818 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4857,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1001 20),Z5607,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1750,Z7618,Z1750,Z1750⟩,Z2787⟩,⟨⟨Z262,(R (R Z5030 u39 39) u103 103),Z262,Z262⟩,⟨Z1178,(R (R Z5794 u39 39) u103 103),Z1178,Z1178⟩,Z1960,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z391,Z5182,Z391,Z391⟩,⟨(R u74 Z1347 74),Z6834,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R Z2239 u108 108),Z3536⟩,⟨⟨Z560,Z5453,Z560,Z560⟩,⟨(R u93 Z1485 93),(R (R Z7414 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2515 113),Z3873⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4900 u56 56) u120 120),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u93 Z1076 93),Z5661,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7716 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2939 113)⟩,⟨⟨Z289,(R (R Z5065 u39 39) u103 103),Z289,Z289⟩,⟨Z1198,(R (R Z5827 u39 39) u103 103),Z1198,Z1198⟩,Z2045,(R u128 Z3242 128)⟩,⟨⟨(R u74 Z486 74),Z5246,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1389,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z1389,Z1389⟩,(R u45 Z2330 45),Z3620⟩,⟨⟨Z671,(R (R Z5504 u56 56) u120 120),Z671,Z671⟩,⟨(R u29 Z1510 29),(R (R Z7439 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2557 113),(R (R Z4743 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4933 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1119,(R (R Z5703 u56 56) u120 120),Z1119,Z1119⟩,Z1847,(R u124 Z2985 124)⟩,⟨⟨(R Z323 u39 39),Z5114,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1235,(R (R Z6733 u16 16) u80 80),Z1235,Z1235⟩,(R u45 Z2084 45),Z3327⟩,⟨⟨(R u74 Z506 74),Z5283,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1411,(R (R Z7111 u44 44) u108 108),Z1411,Z1411⟩,(R u109 Z2362 109),Z3719⟩,⟨⟨Z883,Z5533,Z883,Z883⟩,⟨(R u29 Z1564 29),Z7489,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2617 113),Z4783⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4994 u39 39) u103 103),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1144,Z5736,Z1144,Z1144⟩,(R u109 Z1905 109),(R u124 Z3028 124)⟩,⟨⟨Z356,(R (R Z5149 u39 39) u103 103),Z356,Z356⟩,⟨(R Z1304 u81 81),Z6801,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u74 Z2182 74),Z3454⟩,⟨⟨Z541,(R (R Z5309 u56 56) u120 120),Z541,Z541⟩,⟨Z1445,(R (R Z7363 u44 44) u108 108),Z1445,Z1445⟩,(R u109 Z2424 109),Z3773⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5565 u39 39) u103 103),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1627 u16 16),Z7552,(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2751,Z4825⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4872 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z1005 20),(R (R (R (R Z5628 u39 39) u56 56) u103 103) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1756,Z7638,Z1756,Z1756⟩,Z2828⟩,⟨⟨Z273,(R (R Z5038 u56 56) u120 120),Z273,Z273⟩,⟨Z1182,Z5800,Z1182,Z1182⟩,Z1966,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R Z400 u80 80),(R (R Z5214 u39 39) u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u74 Z1353 74),Z6857,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u45 Z2298 45),Z3572⟩,⟨⟨Z564,Z5462,Z564,Z564⟩,⟨(R u93 Z1493 93),(R (R Z7418 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2527 49),Z3877⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4909,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1088 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1818,(R (R Z7749 u44 44) u108 108),Z1818,Z1818⟩,Z2953⟩,⟨⟨Z293,Z5072,Z293,Z293⟩,⟨(R u20 Z1202 20),(R (R (R (R Z5834 u39 39) u56 56) u103 103) u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R (R Z2055 u39 39) u56 56),(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u74 Z492 74),Z5256,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1394,(R (R Z7009 u44 44) u108 108),Z1394,Z1394⟩,(R u45 Z2334 45),Z3642⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5510,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2579 49),Z4751⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4960,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1125,(R (R Z5717 u39 39) u103 103),Z1125,Z1125⟩,Z1854,Z2989⟩,⟨⟨Z332,Z5126,Z332,Z332⟩,⟨(R Z1251 u120 120),(R (R Z6779 u16 16) u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u109 Z2115 109),Z3339⟩,⟨⟨(R u74 Z510 74),(R (R Z5290 u39 39) u103 103),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u20 Z1415 20),(R (R Z7154 u44 44) u108 108),(R u20 Z1415 20),(R u20 Z1415 20)⟩,Z2382,Z3756⟩,⟨⟨Z926,Z5540,Z926,Z926⟩,⟨(R u29 Z1568 29),Z7496,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u124 Z2668 124),Z4806⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5004 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,(R (R Z5749 u56 56) u120 120),Z1148,Z1148⟩,Z1924,(R u124 Z3033 124)⟩,⟨⟨Z363,(R (R Z5161 u56 56) u120 120),Z363,Z363⟩,⟨Z1322,Z6810,Z1322,Z1322⟩,Z2209,Z3460⟩,⟨⟨Z545,Z5426,Z545,Z545⟩,⟨(R u124 Z1452 124),(R (R Z7398 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R (R Z2459 u16 16) u64 64),Z3820⟩,⟨⟨(R Z988 u81 81),(R (R Z5573 u56 56) u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1631 u16 16) u64 64),Z7572,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,Z2768,Z4837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4879 u39 39) u56 56) u103 103) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1009 20),(R (R Z5639 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1762 u97 97),(R (R Z7667 u44 44) u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z281,Z5046,Z281,Z281⟩,⟨Z1187,(R (R Z5813 u56 56) u120 120),Z1187,Z1187⟩,Z1972,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z404 u80 80),(R (R Z5227 u39 39) u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1370,(R (R Z6886 u16 16) u80 80),Z1370,Z1370⟩,(R u109 Z2313 109),Z3595⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),(R (R Z5482 u39 39) u103 103),(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨(R u29 Z1502 29),(R (R Z7428 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2549 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4914,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,(R (R (R (R Z5683 u39 39) u56 56) u103 103) u120 120),Z1102,Z1102⟩,⟨Z1824,(R (R Z7776 u44 44) u108 108),Z1824,Z1824⟩,(R Z2968 u60 60)⟩,⟨⟨Z297,(R (R Z5094 u39 39) u103 103),Z297,Z297⟩,⟨(R u20 Z1207 20),(R (R Z5848 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2071,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u74 Z498 74),(R (R Z5264 u56 56) u120 120),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1402,(R (R Z7068 u16 16) u80 80),Z1402,Z1402⟩,(R u45 Z2338 45),Z3675⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5520,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z7463 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2603 113),(R (R Z4764 u56 56) u120 120)⟩⟩,⟨⟨⟨Z176,Z4972,Z176,Z176⟩,⟨Z1133,Z5724,Z1133,Z1133⟩,Z1863,Z2999⟩,⟨⟨Z347,Z5136,Z347,Z347⟩,⟨(R u29 Z1255 29),(R (R Z6783 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2133 u97 97),Z3395⟩,⟨⟨Z515,Z5297,Z515,Z515⟩,⟨(R u20 Z1421 20),(R (R Z7299 u16 16) u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u45 Z2394 45),Z3761⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5551 u39 39) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u93 Z1582 93),Z7507,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2708 113),Z4813⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5017 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1158,(R (R (R (R Z5764 u39 39) u56 56) u103 103) u120 120),Z1158,Z1158⟩,Z1937,Z3038⟩,⟨⟨Z372,(R (R (R (R Z5168 u39 39) u56 56) u103 103) u120 120),Z372,Z372⟩,⟨(R Z1333 u10 10),Z6818,(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2230,Z3465⟩,⟨⟨Z550,(R (R Z5435 u39 39) u103 103),Z550,Z550⟩,⟨(R u29 Z1468 29),(R (R Z7402 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u128 Z2475 128),Z3842⟩,⟨⟨(R u20 Z993 20),Z5587,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1653 u80 80),Z7582,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2778,Z4842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4851 u39 39) u103 103),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z998 20),(R (R Z5600 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1735 u33 33),(R (R Z7612 u44 44) u108 108),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R Z2783 u120 120)⟩,⟨⟨Z250,Z5027,Z250,Z250⟩,⟨Z1172,Z5788,Z1172,Z1172⟩,Z1954,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z385,Z5177,Z385,Z385⟩,⟨(R u74 Z1343 74),Z6829,(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R Z2236 u108 108),Z3527⟩,⟨⟨Z557,Z5447,Z557,Z557⟩,⟨(R u29 Z1477 29),(R (R Z7411 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2508 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4888,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1051 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1800,Z7706,Z1800,Z1800⟩,(R u113 Z2928 113)⟩,⟨⟨Z286,Z5061,Z286,Z286⟩,⟨Z1195,(R (R Z5822 u39 39) u103 103),Z1195,Z1195⟩,Z2030,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z5239 u39 39) u103 103),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1384,(R (R Z6935 u16 16) u80 80),Z1384,Z1384⟩,(R u109 Z2322 109),Z3617⟩,⟨⟨Z599,Z5492,Z599,Z599⟩,⟨(R u29 Z1507 29),(R (R Z7436 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2554 113),Z4733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4922,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,Z5692,Z1114,Z1114⟩,⟨Z1834,(R (R Z7801 u44 44) u108 108),Z1834,Z1834⟩,Z2979⟩,⟨⟨Z308,Z5106,Z308,Z308⟩,⟨(R u20 Z1218 20),Z5862,(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R (R Z2081 u103 103) u120 120),Z3318⟩,⟨⟨(R u74 Z503 74),(R (R Z5277 u39 39) u103 103),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1408,(R (R Z7076 u16 16) u80 80),Z1408,Z1408⟩,(R u109 Z2359 109),Z3708⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z5528 u56 56) u120 120),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2614 113),(R (R Z4776 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4987 u56 56) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1140,(R (R Z5730 u39 39) u103 103),Z1140,Z1140⟩,(R Z1870 u108 108),Z3018⟩,⟨⟨(R Z352 u103 103),(R (R Z5144 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1292 93),Z6794,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u74 Z2171 74),Z3437⟩,⟨⟨Z525,Z5305,Z525,Z525⟩,⟨Z1440,(R (R Z7346 u44 44) u108 108),Z1440,Z1440⟩,(R u109 Z2412 109),Z3767⟩,⟨⟨(R Z962 u17 17),(R (R Z5561 u39 39) u103 103),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1594 93),(R (R Z7532 u44 44) u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2731 u125 125),Z4821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1002 20),(R (R Z5617 u39 39) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1751,Z7633,Z1751,Z1751⟩,Z2802⟩,⟨⟨Z263,(R (R (R (R Z5032 u39 39) u56 56) u103 103) u120 120),Z263,Z263⟩,⟨Z1179,(R (R Z5795 u39 39) u103 103),Z1179,Z1179⟩,Z1962,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z392,(R (R Z5188 u56 56) u120 120),Z392,Z392⟩,⟨(R u74 Z1349 74),(R (R Z6841 u44 44) u108 108),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R Z2240 u108 108),Z3540⟩,⟨⟨Z561,(R (R Z5456 u39 39) u103 103),Z561,Z561⟩,⟨(R u93 Z1486 93),(R (R Z7415 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4903,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),Z5662,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7734 u44 44) u108 108),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2942 u125 125)⟩,⟨⟨Z290,Z5066,Z290,Z290⟩,⟨Z1199,(R (R (R (R Z5828 u39 39) u56 56) u103 103) u120 120),Z1199,Z1199⟩,Z2048,(R u128 Z3245 128)⟩,⟨⟨(R u74 Z488 74),Z5247,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1390,(R (R Z6940 u16 16) u80 80),Z1390,Z1390⟩,(R u45 Z2331 45),Z3632⟩,⟨⟨(R (R (R Z692 u10 10) u13 13) u16 16),(R (R Z5505 u56 56) u120 120),(R (R (R Z692 u10 10) u13 13) u16 16),(R (R (R Z692 u10 10) u13 13) u16 16)⟩,⟨(R u93 Z1527 93),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2558 113),Z4744⟩⟩,⟨⟨⟨Z141,Z4936,Z141,Z141⟩,⟨Z1120,(R (R Z5704 u56 56) u120 120),Z1120,Z1120⟩,Z1848,(R u124 Z2986 124)⟩,⟨⟨Z328,(R (R Z5119 u39 39) u103 103),Z328,Z328⟩,⟨Z1241,(R (R Z6741 u44 44) u108 108),Z1241,Z1241⟩,(R u45 Z2090 45),Z3331⟩,⟨⟨(R u74 Z507 74),(R (R Z5285 u39 39) u103 103),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1412,(R (R Z7121 u44 44) u108 108),Z1412,Z1412⟩,(R u109 Z2363 109),Z3722⟩,⟨⟨(R u20 Z894 20),(R (R Z5534 u39 39) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1565 29),Z7490,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2626,Z4799⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4995,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1145,Z5737,Z1145,Z1145⟩,(R u109 Z1906 109),(R u124 Z3029 124)⟩,⟨⟨Z357,(R (R Z5153 u56 56) u120 120),Z357,Z357⟩,⟨Z1307,Z6806,Z1307,Z1307⟩,(R Z2183 u108 108),Z3455⟩,⟨⟨Z542,Z5312,Z542,Z542⟩,⟨(R u124 Z1446 124),(R (R Z7370 u44 44) u108 108),(R u124 Z1446 124),(R u124 Z1446 124)⟩,Z2435,Z3774⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5568 u56 56) u120 120),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1628 u64 64),Z7567,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2752,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4876 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1006 20),(R (R Z5630 u39 39) u103 103),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1759 u97 97),(R (R Z7645 u44 44) u108 108),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2831⟩,⟨⟨Z275,Z5040,Z275,Z275⟩,⟨Z1183,Z5801,Z1183,Z1183⟩,Z1967,Z3158⟩,⟨⟨(R Z401 u80 80),(R (R Z5218 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1355,(R (R Z6863 u44 44) u108 108),Z1355,Z1355⟩,(R u45 Z2302 45),Z3575⟩,⟨⟨Z565,Z5463,Z565,Z565⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7423 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 Z2528 49),Z3878⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4910,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1091 u81 81),Z5678,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1819,(R (R Z7750 u44 44) u108 108),Z1819,Z1819⟩,Z2963⟩,⟨⟨Z294,Z5088,Z294,Z294⟩,⟨Z1203,(R (R Z5837 u39 39) u103 103),Z1203,Z1203⟩,(R Z2056 u56 56),(R u128 Z3293 128)⟩,⟨⟨(R u74 Z495 74),Z5257,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1395,(R (R Z7017 u44 44) u108 108),Z1395,Z1395⟩,(R u45 Z2335 45),Z3649⟩,⟨⟨(R (R Z696 u10 10) u13 13),(R (R Z5513 u39 39) u103 103),(R (R Z696 u10 10) u13 13),(R (R Z696 u10 10) u13 13)⟩,⟨(R u93 Z1532 93),(R (R Z7456 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2586 49),Z4756⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4962 u56 56) u120 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1127,Z5718,Z1127,Z1127⟩,Z1856,Z2990⟩,⟨⟨Z334,Z5127,Z334,Z334⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z6780 u16 16) u80 80),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,(R u109 Z2121 109),Z3373⟩,⟨⟨(R u74 Z511 74),(R (R Z5291 u39 39) u103 103),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1416,(R (R Z7156 u44 44) u108 108),Z1416,Z1416⟩,(R u45 Z2383 45),Z3758⟩,⟨⟨Z927,Z5541,Z927,Z927⟩,⟨(R u29 Z1569 29),Z7501,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2677 u84 84) u120 120),(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5008 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1151,Z5752,Z1151,Z1151⟩,Z1931,(R u124 Z3034 124)⟩,⟨⟨Z365,Z5164,Z365,Z365⟩,⟨(R Z1328 u10 10),(R (R Z6811 u44 44) u108 108),(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R Z2211 u44 44),Z3462⟩,⟨⟨Z546,(R (R Z5427 u56 56) u120 120),Z546,Z546⟩,⟨(R u124 Z1455 124),(R (R Z7399 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3823⟩,⟨⟨(R u20 Z990 20),(R (R Z5582 u56 56) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z7578,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z2769,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4881 u39 39) u103 103),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u20 Z1011 20),Z5642,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R Z1763 u97 97),(R (R Z7671 u44 44) u108 108),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z282,(R (R Z5052 u56 56) u120 120),Z282,Z282⟩,⟨Z1190,(R (R Z5817 u39 39) u103 103),Z1190,Z1190⟩,Z1973,(R Z3183 u61 61)⟩,⟨⟨(R Z405 u80 80),(R (R Z5231 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1376,(R (R Z6894 u44 44) u108 108),Z1376,Z1376⟩,(R u109 Z2314 109),Z3613⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R (R (R Z5484 u39 39) u56 56) u103 103) u120 120),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1503 29),(R (R Z7429 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2550 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4915,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1105,(R (R Z5685 u39 39) u103 103),Z1105,Z1105⟩,⟨Z1825,(R (R Z7777 u44 44) u108 108),Z1825,Z1825⟩,(R Z2970 u60 60)⟩,⟨⟨Z298,Z5095,Z298,Z298⟩,⟨Z1209,(R (R Z5849 u56 56) u120 120),Z1209,Z1209⟩,Z2074,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u74 Z499 74),Z5266,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1403,(R (R Z7069 u16 16) u80 80),Z1403,Z1403⟩,(R u45 Z2339 45),Z3689⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5521,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z7464 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2604 113),Z4766⟩⟩,⟨⟨⟨Z178,(R (R Z4975 u56 56) u120 120),Z178,Z178⟩,⟨Z1134,(R (R Z5725 u39 39) u103 103),Z1134,Z1134⟩,(R Z1865 u108 108),Z3011⟩,⟨⟨(R Z348 u103 103),Z5137,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1266 29),(R (R Z6785 u16 16) u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,Z2136,Z3397⟩,⟨⟨Z518,(R (R Z5299 u56 56) u120 120),Z518,Z518⟩,⟨(R u20 Z1424 20),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u45 Z2395 45),Z3762⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5555 u56 56) u120 120),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u93 Z1590 93),(R (R Z7515 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2713 113),Z4814⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5021 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1164,(R (R Z5767 u39 39) u103 103),Z1164,Z1164⟩,Z1940,Z3042⟩,⟨⟨(R Z377 u16 16),(R (R Z5170 u39 39) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1335,Z6819,Z1335,Z1335⟩,Z2231,Z3467⟩,⟨⟨Z551,(R (R Z5439 u56 56) u120 120),Z551,Z551⟩,⟨(R u29 Z1469 29),(R (R Z7403 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2483 u80 80) u108 108),Z3848⟩,⟨⟨(R u20 Z994 20),(R (R Z5590 u39 39) u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1712,Z7583,Z1712,Z1712⟩,Z2779,(R (R Z4845 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4852,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z999 20),Z5603,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1736 u33 33),(R (R Z7614 u44 44) u108 108),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R Z2784 u120 120)⟩,⟨⟨Z259,Z5028,Z259,Z259⟩,⟨Z1175,(R (R Z5789 u39 39) u103 103),Z1175,Z1175⟩,Z1956,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z386,(R (R Z5179 u56 56) u120 120),Z386,Z386⟩,⟨Z1344,(R (R Z6832 u44 44) u108 108),Z1344,Z1344⟩,(R Z2237 u108 108),Z3528⟩,⟨⟨Z558,(R (R Z5450 u56 56) u120 120),Z558,Z558⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7412 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2511 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4896,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1065 u17 17),Z5656,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1811,(R (R Z7712 u44 44) u108 108),Z1811,Z1811⟩,(R u113 Z2933 113)⟩,⟨⟨Z287,Z5062,Z287,Z287⟩,⟨Z1196,(R (R (R (R Z5824 u39 39) u56 56) u103 103) u120 120),Z1196,Z1196⟩,Z2041,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z5243 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1385,(R (R Z6937 u16 16) u80 80),Z1385,Z1385⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3618⟩,⟨⟨(R u74 Z605 74),(R (R Z5495 u56 56) u120 120),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u29 Z1508 29),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2555 113),Z4736⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4926,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1116,(R (R Z5694 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1837,(R (R Z7818 u44 44) u108 108),Z1837,Z1837⟩,(R u124 Z2983 124)⟩,⟨⟨Z314,(R (R Z5107 u39 39) u103 103),Z314,Z314⟩,⟨Z1229,(R (R Z5871 u56 56) u120 120),Z1229,Z1229⟩,(R Z2082 u120 120),Z3325⟩,⟨⟨(R u74 Z504 74),Z5278,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1409,(R (R Z7100 u44 44) u108 108),Z1409,Z1409⟩,(R u109 Z2360 109),Z3710⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5530,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2615 113),(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨Z189,Z4990,Z189,Z189⟩,⟨Z1142,(R (R Z5731 u39 39) u103 103),Z1142,Z1142⟩,Z1871,(R Z3023 u60 60)⟩,⟨⟨Z353,Z5146,Z353,Z353⟩,⟨(R u93 Z1293 93),Z6795,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u74 Z2172 74),Z3451⟩,⟨⟨Z531,Z5306,Z531,Z531⟩,⟨Z1442,Z7348,Z1442,Z1442⟩,(R u109 Z2420 109),Z3769⟩,⟨⟨Z979,(R (R (R (R Z5562 u39 39) u56 56) u103 103) u120 120),Z979,Z979⟩,⟨(R u93 Z1595 93),(R (R Z7546 u44 44) u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2734,(R (R Z4822 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4864 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1003 20),(R (R Z5621 u56 56) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1753,(R (R Z7636 u44 44) u108 108),Z1753,Z1753⟩,Z2805⟩,⟨⟨Z267,(R (R Z5034 u39 39) u103 103),Z267,Z267⟩,⟨Z1180,Z5796,Z1180,Z1180⟩,Z1963,(R u124 Z3093 124)⟩,⟨⟨Z395,(R (R Z5189 u56 56) u120 120),Z395,Z395⟩,⟨(R u74 Z1350 74),(R (R Z6849 u44 44) u108 108),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2241,Z3564⟩,⟨⟨Z562,Z5457,Z562,Z562⟩,⟨(R u93 Z1489 93),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2522,Z3875⟩⟩,⟨⟨⟨Z88,Z4906,Z88,Z88⟩,⟨(R u93 Z1082 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1815 u97 97),(R (R Z7741 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2946⟩,⟨⟨Z291,(R (R Z5069 u56 56) u120 120),Z291,Z291⟩,⟨Z1200,(R (R Z5831 u39 39) u103 103),Z1200,Z1200⟩,(R (R Z2051 u39 39) u56 56),(R u128 Z3246 128)⟩,⟨⟨(R u74 Z489 74),(R (R Z5250 u39 39) u103 103),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1391,(R (R Z6941 u16 16) u80 80),Z1391,Z1391⟩,(R u45 Z2332 45),Z3635⟩,⟨⟨(R (R (R Z693 u10 10) u13 13) u16 16),Z5508,(R (R (R Z693 u10 10) u13 13) u16 16),(R (R (R Z693 u10 10) u13 13) u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2574,(R (R Z4747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4957,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1122,Z5707,Z1122,Z1122⟩,Z1850,(R u124 Z2987 124)⟩,⟨⟨Z329,(R (R Z5123 u56 56) u120 120),Z329,Z329⟩,⟨(R Z1248 u84 84),(R (R Z6764 u16 16) u80 80),(R Z1248 u84 84),(R Z1248 u84 84)⟩,(R Z2107 u33 33),Z3333⟩,⟨⟨(R u74 Z508 74),(R (R Z5286 u39 39) u103 103),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1413,(R (R Z7138 u44 44) u108 108),Z1413,Z1413⟩,(R u109 Z2364 109),Z3733⟩,⟨⟨Z900,Z5535,Z900,Z900⟩,⟨(R u29 Z1566 29),(R (R Z7494 u44 44) u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2628,Z4802⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z4998 u56 56) u120 120),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1146,(R (R Z5739 u56 56) u120 120),Z1146,Z1146⟩,(R u109 Z1917 109),(R u124 Z3031 124)⟩,⟨⟨Z359,(R (R Z5157 u39 39) u103 103),Z359,Z359⟩,⟨Z1311,Z6807,Z1311,Z1311⟩,Z2189,Z3456⟩,⟨⟨Z543,Z5420,Z543,Z543⟩,⟨(R u124 Z1449 124),(R (R Z7378 u44 44) u108 108),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R (R Z2456 u44 44) u64 64),Z3811⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5570,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z7568,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2754,(R (R Z4830 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4877 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1007 20),(R (R Z5631 u39 39) u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1760 u97 97),(R (R Z7653 u44 44) u108 108),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z276,Z5041,Z276,Z276⟩,⟨Z1184,(R (R Z5803 u56 56) u120 120),Z1184,Z1184⟩,Z1969,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z402,Z5220,Z402,Z402⟩,⟨Z1360,(R (R Z6864 u44 44) u108 108),Z1360,Z1360⟩,(R u45 Z2303 45),Z3589⟩,⟨⟨Z573,(R (R Z5473 u39 39) u103 103),Z573,Z573⟩,⟨Z1500,(R (R Z7426 u16 16) u80 80),Z1500,Z1500⟩,(R u49 Z2530 49),Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4912,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R (R Z5680 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1821,(R (R Z7752 u44 44) u108 108),Z1821,Z1821⟩,Z2964⟩,⟨⟨Z295,Z5089,Z295,Z295⟩,⟨Z1204,Z5842,Z1204,Z1204⟩,Z2067,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u74 Z496 74),Z5259,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1400,(R (R Z7053 u16 16) u80 80),Z1400,Z1400⟩,(R u45 Z2336 45),Z3665⟩,⟨⟨(R u74 Z714 74),(R (R Z5517 u56 56) u120 120),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u93 Z1533 93),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2587 49),Z4757⟩⟩,⟨⟨⟨Z172,Z4964,Z172,Z172⟩,⟨Z1131,(R (R Z5721 u56 56) u120 120),Z1131,Z1131⟩,Z1857,Z2991⟩,⟨⟨Z340,(R (R Z5130 u39 39) u103 103),Z340,Z340⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z6781 u16 16) u80 80),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,(R u109 Z2122 109),Z3384⟩,⟨⟨Z512,(R (R Z5294 u56 56) u120 120),Z512,Z512⟩,⟨(R u20 Z1418 20),(R (R Z7295 u16 16) u80 80),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u45 Z2385 45),Z3759⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5546,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1580 93),(R (R Z7505 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2682 49),Z4811⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5010,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,(R (R Z5757 u56 56) u120 120),Z1154,Z1154⟩,Z1934,(R u124 Z3035 124)⟩,⟨⟨Z366,(R (R Z5165 u39 39) u103 103),Z366,Z366⟩,⟨Z1329,Z6812,Z1329,Z1329⟩,(R Z2212 u44 44),Z3463⟩,⟨⟨Z547,Z5429,Z547,Z547⟩,⟨(R u124 Z1458 124),(R (R Z7400 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3824⟩,⟨⟨(R u20 Z991 20),(R (R Z5583 u56 56) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u128 Z1641 128),Z7579,(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2770,Z4839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4882 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,(R (R Z5648 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1765,(R (R Z7690 u44 44) u108 108),Z1765,Z1765⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z283,(R (R Z5053 u56 56) u120 120),Z283,Z283⟩,⟨Z1191,(R (R Z5818 u39 39) u103 103),Z1191,Z1191⟩,Z1974,(R u128 Z3195 128)⟩,⟨⟨(R (R Z429 u10 10) u13 13),Z5234,(R (R Z429 u10 10) u13 13),(R (R Z429 u10 10) u13 13)⟩,⟨Z1380,(R (R Z6925 u44 44) u108 108),Z1380,Z1380⟩,(R u109 Z2315 109),Z3614⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),(R (R Z5486 u39 39) u103 103),(R (R (R Z591 u10 10) u16 16) u44 44),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,⟨(R u29 Z1504 29),(R (R Z7430 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2551 113),Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4917 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1107,(R (R Z5686 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1828,(R (R Z7779 u44 44) u108 108),Z1828,Z1828⟩,(R u124 Z2973 124)⟩,⟨⟨Z299,(R (R Z5098 u56 56) u120 120),Z299,Z299⟩,⟨(R u20 Z1212 20),Z5852,(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R (R Z2077 u103 103) u120 120),(R u128 Z3306 128)⟩,⟨⟨(R u74 Z500 74),Z5267,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1404,(R (R Z7070 u16 16) u80 80),Z1404,Z1404⟩,(R u109 Z2356 109),Z3690⟩,⟨⟨(R Z750 u13 13),Z5523,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1552,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z1552,Z1552⟩,(R u113 Z2605 113),Z4767⟩⟩,⟨⟨⟨Z180,Z4977,Z180,Z180⟩,⟨Z1135,(R (R Z5726 u39 39) u103 103),Z1135,Z1135⟩,(R Z1866 u108 108),Z3012⟩,⟨⟨(R Z349 u103 103),Z5139,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1281 93),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R Z2158 u10 10) u44 44),Z3399⟩,⟨⟨Z519,Z5301,Z519,Z519⟩,⟨Z1425,(R (R Z7313 u44 44) u108 108),Z1425,Z1425⟩,(R u45 Z2398 45),Z3763⟩,⟨⟨(R Z934 u81 81),Z5557,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1591 93),Z7516,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2714 113),Z4815⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5022,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,(R (R Z5770 u56 56) u120 120),Z1167,Z1167⟩,Z1943,Z3043⟩,⟨⟨(R Z379 u16 16),(R (R Z5171 u39 39) u103 103),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u74 Z1336 74),(R (R Z6822 u44 44) u108 108),(R u74 Z1336 74),(R u74 Z1336 74)⟩,Z2232,Z3498⟩,⟨⟨Z554,Z5441,Z554,Z554⟩,⟨(R u29 Z1470 29),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3852⟩,⟨⟨(R u20 Z995 20),(R (R Z5594 u56 56) u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1723,(R (R Z7590 u44 44) u108 108),Z1723,Z1723⟩,Z2780,Z4847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4855 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1000 20),(R (R Z5604 u56 56) u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1749,(R (R Z7616 u44 44) u108 108),Z1749,Z1749⟩,(R Z2786 u120 120)⟩,⟨⟨Z261,(R (R Z5029 u39 39) u103 103),Z261,Z261⟩,⟨Z1177,(R (R (R (R Z5792 u39 39) u56 56) u103 103) u120 120),Z1177,Z1177⟩,Z1957,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z389,Z5181,Z389,Z389⟩,⟨(R u74 Z1345 74),Z6833,(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R Z2238 u108 108),Z3531⟩,⟨⟨Z559,Z5452,Z559,Z559⟩,⟨(R u93 Z1484 93),(R (R Z7413 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2512 113),Z3868⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4899 u56 56) u120 120),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u93 Z1070 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7715 u44 44) u108 108),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z288,Z5064,Z288,Z288⟩,⟨Z1197,(R (R Z5826 u39 39) u103 103),Z1197,Z1197⟩,Z2043,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z5245,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,(R (R Z6938 u16 16) u80 80),Z1388,Z1388⟩,Z2329,Z3619⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5497,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1509 29),(R (R Z7438 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2556 113),Z4742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4930,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1117,Z5697,Z1117,Z1117⟩,⟨Z1845,(R (R Z7830 u44 44) u108 108),Z1845,Z1845⟩,(R u124 Z2984 124)⟩,⟨⟨Z317,(R (R Z5111 u56 56) u120 120),Z317,Z317⟩,⟨Z1230,(R (R Z6716 u16 16) u80 80),Z1230,Z1230⟩,Z2083,Z3326⟩,⟨⟨(R u74 Z505 74),(R (R Z5281 u56 56) u120 120),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1410,Z7101,Z1410,Z1410⟩,(R u109 Z2361 109),Z3716⟩,⟨⟨(R Z776 u77 77),Z5531,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1557 29),(R (R Z7474 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2616 113),Z4782⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4991,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1143,(R (R Z5734 u56 56) u120 120),Z1143,Z1143⟩,(R (R Z1894 u33 33) u39 39),(R u124 Z3026 124)⟩,⟨⟨Z354,Z5147,Z354,Z354⟩,⟨(R u93 Z1299 93),(R (R Z6799 u44 44) u108 108),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u74 Z2180 74),Z3452⟩,⟨⟨Z539,(R (R Z5308 u56 56) u120 120),Z539,Z539⟩,⟨(R u124 Z1443 124),(R (R Z7355 u44 44) u108 108),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2421 109),Z3771⟩,⟨⟨Z980,(R (R Z5564 u39 39) u103 103),Z980,Z980⟩,⟨Z1606,(R (R Z7550 u44 44) u108 108),Z1606,Z1606⟩,Z2742,Z4824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4869,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1004 20),Z5623,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1755,Z7637,Z1755,Z1755⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z271,(R (R Z5035 u39 39) u103 103),Z271,Z271⟩,⟨Z1181,(R (R Z5798 u56 56) u120 120),Z1181,Z1181⟩,Z1964,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z398,Z5192,Z398,Z398⟩,⟨(R u74 Z1352 74),(R (R Z6856 u44 44) u108 108),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u45 Z2297 45),Z3566⟩,⟨⟨Z563,(R (R Z5460 u56 56) u120 120),Z563,Z563⟩,⟨(R u93 Z1490 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2525 49),Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4908,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z5671,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7748 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2952⟩,⟨⟨Z292,Z5071,Z292,Z292⟩,⟨Z1201,(R (R (R (R Z5833 u39 39) u56 56) u103 103) u120 120),Z1201,Z1201⟩,(R (R Z2053 u39 39) u56 56),(R Z3263 u125 125)⟩,⟨⟨(R u74 Z491 74),(R (R Z5254 u56 56) u120 120),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1393,(R (R Z6994 u44 44) u108 108),Z1393,Z1393⟩,(R u45 Z2333 45),Z3639⟩,⟨⟨(R (R (R Z694 u10 10) u13 13) u16 16),Z5509,(R (R (R Z694 u10 10) u13 13) u16 16),(R (R (R Z694 u10 10) u13 13) u16 16)⟩,⟨(R u93 Z1529 93),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2578 49),Z4750⟩⟩,⟨⟨⟨Z159,(R (R Z4958 u39 39) u103 103),Z159,Z159⟩,⟨Z1124,Z5715,Z1124,Z1124⟩,Z1851,(R u124 Z2988 124)⟩,⟨⟨Z331,Z5125,Z331,Z331⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z6772 u44 44) u108 108),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,(R u109 Z2110 109),Z3337⟩,⟨⟨(R u74 Z509 74),(R (R (R (R Z5288 u39 39) u56 56) u103 103) u120 120),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1414,(R (R Z7145 u44 44) u108 108),Z1414,Z1414⟩,(R u109 Z2365 109),Z3735⟩,⟨⟨Z901,(R (R Z5538 u56 56) u120 120),Z901,Z901⟩,⟨(R u29 Z1567 29),Z7495,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u124 Z2662 124),(R (R Z4805 u39 39) u103 103)⟩⟩,⟨⟨⟨Z194,Z5003,Z194,Z194⟩,⟨Z1147,(R (R Z5748 u56 56) u120 120),Z1147,Z1147⟩,(R (R Z1920 u97 97) u103 103),(R u124 Z3032 124)⟩,⟨⟨Z360,Z5158,Z360,Z360⟩,⟨Z1316,Z6808,Z1316,Z1316⟩,Z2205,Z3458⟩,⟨⟨Z544,(R (R Z5423 u39 39) u103 103),Z544,Z544⟩,⟨Z1451,(R (R Z7380 u44 44) u108 108),Z1451,Z1451⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3813⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5571,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7571 u44 44) u108 108),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R Z2757 u56 56),(R (R Z4834 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4878 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1008 20),(R (R Z5634 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1761 u97 97),(R (R Z7660 u44 44) u108 108),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R Z2835 u120 120)⟩,⟨⟨Z277,(R (R Z5043 u56 56) u120 120),Z277,Z277⟩,⟨Z1186,(R (R Z5812 u56 56) u120 120),Z1186,Z1186⟩,Z1971,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z403 u80 80),Z5221,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1369,Z6869,Z1369,Z1369⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3591⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),(R (R Z5481 u39 39) u103 103),(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,⟨(R u29 Z1501 29),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2531 49),Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4913 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1099,(R (R Z5682 u39 39) u103 103),Z1099,Z1099⟩,⟨Z1822,(R (R Z7769 u44 44) u108 108),Z1822,Z1822⟩,Z2965⟩,⟨⟨Z296,Z5091,Z296,Z296⟩,⟨(R u20 Z1206 20),(R (R Z5843 u56 56) u120 120),(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2069,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u74 Z497 74),(R (R Z5260 u39 39) u103 103),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1401,(R (R Z7061 u44 44) u108 108),Z1401,Z1401⟩,(R u45 Z2337 45),Z3668⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5519,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z7462 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2602 113),(R (R Z4760 u39 39) u103 103)⟩⟩,⟨⟨⟨Z174,(R (R Z4971 u39 39) u103 103),Z174,Z174⟩,⟨Z1132,Z5723,Z1132,Z1132⟩,Z1860,Z2997⟩,⟨⟨Z343,Z5131,Z343,Z343⟩,⟨Z1254,(R (R Z6782 u16 16) u80 80),Z1254,Z1254⟩,(R u109 Z2128 109),Z3393⟩,⟨⟨Z513,Z5296,Z513,Z513⟩,⟨Z1419,(R (R Z7296 u16 16) u80 80),Z1419,Z1419⟩,(R u45 Z2386 45),Z3760⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5547 u56 56) u120 120),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u93 Z1581 93),Z7506,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2693 49),Z4812⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5011,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,(R (R Z5763 u39 39) u103 103),Z1155,Z1155⟩,Z1936,Z3037⟩,⟨⟨Z369,(R (R Z5166 u39 39) u103 103),Z369,Z369⟩,⟨(R Z1330 u10 10),Z6813,(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2229,Z3464⟩,⟨⟨Z548,Z5430,Z548,Z548⟩,⟨(R Z1460 u84 84),(R (R Z7401 u16 16) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u128 Z2469 128),Z3830⟩,⟨⟨(R u20 Z992 20),Z5586,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u128 Z1650 128),Z7580,(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2777,(R (R Z4841 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z4885 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),(R (R Z5649 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7698 u44 44) u108 108),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u49 Z2895 49)⟩,⟨⟨Z284,Z5056,Z284,Z284⟩,⟨Z1193,(R (R (R (R Z5819 u39 39) u56 56) u103 103) u120 120),Z1193,Z1193⟩,Z1975,(R u128 Z3198 128)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5235,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1381,(R (R Z6932 u16 16) u80 80),Z1381,Z1381⟩,(R u109 Z2318 109),Z3615⟩,⟨⟨(R u74 Z593 74),(R (R Z5487 u39 39) u103 103),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u29 Z1505 29),(R (R Z7434 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2552 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4919,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,(R (R Z5689 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1830,(R (R Z7797 u44 44) u108 108),Z1830,Z1830⟩,(R u124 Z2975 124)⟩,⟨⟨Z300,Z5100,Z300,Z300⟩,⟨(R u20 Z1213 20),(R (R Z5858 u56 56) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R (R Z2079 u103 103) u120 120),(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u74 Z501 74),(R (R Z5269 u39 39) u103 103),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1406,(R (R Z7074 u16 16) u80 80),Z1406,Z1406⟩,(R u109 Z2357 109),Z3691⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5524 u39 39) u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1553,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z1553,Z1553⟩,(R u113 Z2612 113),Z4769⟩⟩,⟨⟨⟨Z182,Z4980,Z182,Z182⟩,⟨Z1136,(R (R Z5727 u39 39) u103 103),Z1136,Z1136⟩,(R Z1868 u108 108),Z3016⟩,⟨⟨(R Z350 u103 103),(R (R Z5140 u39 39) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1286 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R Z2159 u10 10) u44 44),Z3403⟩,⟨⟨Z522,Z5302,Z522,Z522⟩,⟨(R u20 Z1427 20),(R (R Z7325 u44 44) u108 108),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u109 Z2409 109),Z3764⟩,⟨⟨Z936,(R (R Z5559 u39 39) u103 103),Z936,Z936⟩,⟨(R u93 Z1592 93),Z7517,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2719 113),Z4817⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5023,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1169,(R (R Z5775 u56 56) u120 120),Z1169,Z1169⟩,Z1948,Z3044⟩,⟨⟨Z380,(R (R Z5174 u56 56) u120 120),Z380,Z380⟩,⟨(R u74 Z1341 74),Z6823,(R u74 Z1341 74),(R u74 Z1341 74)⟩,Z2233,Z3512⟩,⟨⟨Z555,Z5442,Z555,Z555⟩,⟨(R u29 Z1473 29),(R (R Z7405 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2506 113),Z3854⟩,⟨⟨(R u20 Z996 20),Z5597,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1729,(R (R Z7598 u44 44) u108 108),Z1729,Z1729⟩,(R Z2781 u120 120),Z4848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27752 ok27752)
